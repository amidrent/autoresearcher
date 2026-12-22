#!/usr/bin/env python3
"""Assemble or replay the closed Wave 2 acceptance manifest (never start compute).

--evidence-dir DIR reads DIR/<gate_name>.json for each of the five gates. Each
file is {"git_head_sha": ..., "evidence": ...}; the evidence is the corresponding
manifest gate, except that gate D omits proof_envelope, leaf_audits, colab_egress,
run_ledger and pipeline_check. These are collected from DIR/live (or --run-dir)
and the candidate's actual `pipeline-check --through-stage 5 --json` output.
--validate-manifest FILE replays the self-contained evidence against this checkout
and the *external* --clearance-policy, without a live admission or GPU access.
The policy and candidate binary are operator inputs, never paths from evidence.

--evidence-dir-t4 DIR takes revision-stamped gate_d_live_t4_leaf.json (command,
run_id, json_file_sha256, lean_source_sha256, baseline_tactics_verified_failing,
sessions.normal_exit) and sigterm_t4_recovery.json (RECOVERY_INPUT below).
Capture first_ledger_sha256 and first_cu_state_sha256 immediately after the
first recovery; collect with --run-dir and --recovery-run-dir after the repeat.
Both T4 modes check --binary (default bin/autoresearcher) against the manifest.
"""

import argparse
import base64
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
STATE = Path.home() / '.local/state/autoresearcher'
SCHEMA = 'ar.w2_acceptance_manifest.v1'
VERSION = '0.5.0.dev2'
GATES = ('gate_a_fast_pass', 'gate_b_privacy', 'gate_c_critic', 'gate_d_live_l4_leaf', 'gate_e_matrix_replay')
FIXTURE = ROOT / 'docs/plans/v050/fixtures/w2_stalled_leaf.json'
FIXTURE_SHA = '9a9917e6bc16dba5f65f1305dcb9fd9c72ca3c958e65df87196a0ce50e975534'
SOURCE_SHA = '4ec87fc39dc6f2f60ad88eb999f960d15c3d6013de7ff181dd01fe292b81b38b'
# ar-lean-lsp-bwrap.py --screen, frozen declaration's lean_statement.
GOAL_SHA = 'eed49b252e0d5ee6076ce4fb561628427350b38e80863a2782eb4dfd723a71d2'
TARGET = 'w2_ellipsoidal_support_upper'
T4_SCHEMA = 'ar.w2_t4_fallback_manifest.v1'
T4_VERSION = '0.5.0'
T4_GATES = ('gate_d_live_t4_leaf', 'l4_refusal_observation', 'sigterm_t4_recovery')
WORKER_SHA = 'f16e05e700d9f3c860d8113e3415fdcbcfc9bfcdbd1b896704c2d3da706abe48'
LEGACY_W2_WORKER_SHA = '3bcd714cc46e9d811e06124f6d6cb2f5cb32a862ab85e349157f1662bbae0881'
T4 = ('AI-MO/Kimina-Prover-RL-1.7B', '1dfd2228afcc35b16eb008a81dfc2b2707750f78', 'T4', 'float16')
L4 = ('Goedel-LM/Goedel-Prover-V2-8B', 'dfd02e6271a58375dfbf3ece0175277cf6b6a89a', 'L4', 'fp8_per_tensor')
ARCHIVES = {'BTN-STD-1', 'Quasar-GD', 'bsu-t1', 'bsu-t2', 'moonshot-tuza-1981'}
FAMILIES = {'anthropic', 'deepseek', 'google', 'openai'}
TAMPERS = {'fast_pass_critic', 'fast_pass_colab', 'impossible_epoch', 'reused_call_id', 'missing_session_settled',
           'zero_cu_elapsed', 'ledger_tab', 'ledger_epoch', 'wrong_cu_total', 'unauthorized_tuple', 'v1_empty_v2_member',
           'unbound_branch', 'post_split_mismatch', 'exhausted_lineage_mismatch'}


def require(ok, reason='invalid evidence'):
    if not ok:
        raise ValueError(reason)


def closed(obj, required, optional=''):
    keys = set(required.split() if isinstance(required, str) else required)
    require(type(obj) is dict and keys <= obj.keys() <= keys | set(optional.split()), 'missing or unexpected field')


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs), 'duplicate field')
    return obj


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique, parse_constant=lambda _: require(False))


def read(path):
    require(not path.is_symlink() and path.is_file() and 0 < path.stat().st_size <= 64 << 20, 'invalid artifact')
    return path.read_bytes()


def canonical(obj):
    # Wire keys are ASCII, integer values exact, CU fractions in thousandths.
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), ensure_ascii=False, allow_nan=False).encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def sha(obj):
    return digest(canonical(obj))


def event_digest(row):
    unsigned = row.copy()
    unsigned.pop('egress_event_sha256', None)
    return sha(unsigned)


def same(got, expected):
    # In particular, JSON true must not compare equal to the integer 1.
    require(canonical(got) == canonical(expected), 'evidence mismatch')


def hex_hash(value, length=64):
    require(type(value) is str and re.fullmatch('[0-9a-f]{%d}' % length, value) and value != '0' * length, 'invalid digest')


def integer(value, low=0, high=2**53-1):
    require(type(value) is int and low <= value <= high, 'invalid count')
    return value


def rows(value, minimum=1):
    require(type(value) is list and len(value) >= minimum, 'missing evidence rows')
    return value


def stamp(value):
    match = re.fullmatch(r'(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)(?:\.(\d{1,9}))?Z', value)
    require(match, 'invalid UTC timestamp')
    secs = datetime.fromisoformat(match[1]).replace(tzinfo=timezone.utc).timestamp()
    return int(secs) * 10**9 + int((match[2] or '').ljust(9, '0'))


def pick(obj, names):
    return {k: obj[k] for k in names.split()}


def head():
    rev = subprocess.check_output(['git', 'rev-parse', '--verify', 'HEAD'], cwd=ROOT, timeout=10).decode().strip()
    hex_hash(rev, 40)
    return rev


def verify_signature(pub, domain, obj, signature=None):
    """Go novelty.V4 domains: inline signatures omitted, not set to null."""
    message = obj.copy()
    if signature is None:
        signature = message.pop('signature')
    sig = base64.b64decode(signature, validate=True)
    require(len(pub) == 32 and len(sig) == 64 and base64.b64encode(sig).decode() == signature, 'bad signature')
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        # RFC 8410 Ed25519 SubjectPublicKeyInfo. No private key is needed.
        (d / 'pub').write_bytes(bytes.fromhex('302a300506032b6570032100') + pub)
        (d / 'sig').write_bytes(sig)
        (d / 'msg').write_bytes(f'autoresearcher/v4/{domain}/v1\0'.encode() + canonical(message))
        result = subprocess.run(['/usr/bin/openssl', 'pkeyutl', '-verify', '-pubin', '-rawin', '-keyform', 'DER',
                                 '-inkey', 'pub', '-sigfile', 'sig', '-in', 'msg'], cwd=d, timeout=10,
                                capture_output=True, env={'PATH': '/usr/bin:/bin'})
        require(result.returncode == 0, 'unauthenticated proof evidence')


def fast_pass(g):
    closed(g, 'command stage_4_mode subprocesses worker_roles colab_subprocess_count critic_calls critic_reviews_dir_absent colab_egress_absent')
    require(g['command'] == 'proof-run' and g['stage_4_mode'] == 'fast_pass')
    for exe in rows(g['subprocesses']):
        require(re.fullmatch(r'[a-zA-Z0-9_.+-]+', exe) and 'colab' not in exe.lower() and 'critic' not in exe.lower())
    same(g['worker_roles'], ['formalizer'])
    integer(g['colab_subprocess_count'], 0, 0)
    integer(g['critic_calls'], 0, 0)
    require(g['critic_reviews_dir_absent'] is True and g['colab_egress_absent'] is True)


def privacy(g):
    closed(g, 'authorization_rejections cli_denylist_rejections unicode_parity rounds leaked_tokens')
    same(g['authorization_rejections'], {'explicit_false_cli': True, 'private_cli': True, 'private_public': True})
    same(g['cli_denylist_rejections'], {k: True for k in ('missing', 'unreadable', 'malformed', 'zero_hashes', 'default_0644', 'default_hardlink')})
    same(g['unicode_parity'], {'ﬁ': 'fi', 'ＡＢＣ': 'abc', 'ß': 'ss', 'İ': 'i\u0307', 'short_subtoken_ignored': True})
    integer(g['leaked_tokens'], 0, 0)
    seen = set()
    for i, row in enumerate(rows(g['rounds'])):
        closed(row, 'round prompt_sha256 leaked_tokens')
        integer(row['round'], i, i)
        integer(row['leaked_tokens'], 0, 0)
        hex_hash(row['prompt_sha256'])
        seen.add(row['prompt_sha256'])
    require(len(seen) == len(g['rounds']) == 4, 'incomplete privacy rounds')


LEDGER = 'schema_version run_id seq prev_entry_sha256 event family epoch controller_tab_id role timestamp_utc signature'
ARTIFACTS = {'critic_reviewed', 'open_prover_attempt', 'colab_session_settled'}


def ledger_entry(entry, pub):
    closed(entry, LEDGER + (' artifact_sha256' if entry['event'] in ARTIFACTS else ''))
    require(entry['schema_version'] == 'ar.run_ledger.v1' and entry['run_id'])
    integer(entry['seq'], 1)
    integer(entry['epoch'])
    stamp(entry['timestamp_utc'])
    if entry['seq'] == 1:
        same(entry['prev_entry_sha256'], '')
    else:
        hex_hash(entry['prev_entry_sha256'])
    if 'artifact_sha256' in entry:
        hex_hash(entry['artifact_sha256'])
    verify_signature(pub, 'run-ledger', entry)


def critic(g, pub, policy):
    closed(g, 'revisions branch_sequence max_rev pass_then_replacement directly_reviewed exhausted_replacement fallback_verdict resigned_tamper_rejected')
    require(len(rows(g['revisions'])) == 2)
    first, last = g['revisions']
    for rev, item in enumerate(g['revisions']):
        closed(item, 'file_sha256 review ledger_entry')
        r, entry = item['review'], item['ledger_entry']
        closed(r, 'schema_version run_id wave_epoch lineage_id branch_id revision blueprint_sha256 critic_family critic_model controller_tab_id verdict findings timestamp_utc signature')
        require(r['schema_version'] == 'ar.critic_review.v1' and item['file_sha256'] == sha(r))
        integer(r['revision'], rev, rev)
        integer(r['wave_epoch'], 1)
        stamp(r['timestamp_utc'])
        hex_hash(r['blueprint_sha256'])
        require(re.fullmatch(r'l(?:0[1-9]|[1-9][0-9])', r['lineage_id']) and r['branch_id'] == 'b01')
        require(r['critic_family'] in ('openai', 'google', 'deepseek') and r['critic_family'] in policy['redteam_pubs'] and
                policy['model_family_map'][r['critic_model']] == r['critic_family'] and
                re.fullmatch('[a-z0-9][a-z0-9._-]{0,31}', r['controller_tab_id']))
        require(r['verdict'] in ('REVISE_SKETCH', 'CONDITION_DEFECT') or rev == 1 and r['verdict'] == 'PASS', 'not a real critic revision')
        findings = rows(r['findings'], int(r['verdict'] != 'PASS'))
        require(len(findings) <= 16)
        for finding in findings:
            closed(finding, 'category severity node_id detail')
            require(finding['category'] in ('logic_gap', 'condition_defect', 'missing_assumption', 'circular_reasoning', 'dependency_gap', 'lean_feasibility') and
                    finding['severity'] in ('minor', 'major', 'critical') and len(finding['node_id'].encode()) <= 128 and
                    finding['detail'].strip() and len(finding['detail'].encode()) <= 2048)
        verify_signature(pub, 'critic-review', r)
        ledger_entry(entry, pub)
        commitment = pick(r, 'lineage_id branch_id revision blueprint_sha256 verdict')
        require(entry['event'] == 'critic_reviewed' and entry['artifact_sha256'] == item['file_sha256'] and
                entry['run_id'] == r['run_id'] and entry['controller_tab_id'] == r['controller_tab_id'] and
                entry['epoch'] == r['wave_epoch'] and entry['family'] == r['critic_family'] and
                entry['role'] == canonical(commitment).decode(), 'critic commitment mismatch')
    identity = 'run_id wave_epoch lineage_id branch_id critic_family'
    same(pick(first['review'], identity), pick(last['review'], identity))
    require(first['review']['controller_tab_id'] != last['review']['controller_tab_id'] and
            first['review']['blueprint_sha256'] != last['review']['blueprint_sha256'] and
            first['ledger_entry']['seq'] < last['ledger_entry']['seq'])
    same(g['branch_sequence'], ['b01', 'b02'])
    same(g['pass_then_replacement'], ['PASS', 'replacement', 'r1'])
    integer(g['max_rev'], 1, 1)
    same(g['directly_reviewed'], {'critic_review_sha256': last['file_sha256'], 'lineage_exhausted': False, 'exhausted_prior_critic_sha256': ''})
    same(g['exhausted_replacement'], {'critic_review_sha256': '', 'lineage_exhausted': True, 'exhausted_prior_critic_sha256': last['file_sha256']})
    require(g['fallback_verdict'] == 'INCONCLUSIVE_FALLBACK' and g['resigned_tamper_rejected'] is True)


PROVENANCE = ('schema_version engine_version run_id challenge_sha256 prover_family strategist_family contributing_families '
              'stage_4_mode status authoritative ledger_head_seq ledger_head_sha256 run_meta_sha256 guard_state_sha256 '
              'proof_graph_sha256 falsify_log_sha256 obstructions_sha256 lemma_vault_index_sha256 audit_receipt_sha256 '
              'simplify_receipt_sha256 citations_trace_sha256 barrier_report_sha256 open_prover_models critic_reviews_sha256 colab_egress_sha256')
MODEL = 'model_repo model_revision_sha gpu effective_dtype'
LEAF = 'call_id branch_id node_id node_revision leaf_decl goal_sha256'
BINDING = LEAF + ' round candidate_sha256 assembled_file assembled_file_sha256 model_repo model_revision_sha local_audit_receipt_sha256 egress_event_sha256'
RECEIPT = ('schema_version run_id ' + LEAF + ' round candidate_index candidate_sha256 assembled_file assembled_file_sha256 '
           'sorry_before sorry_after isolated_passed assembled_passed axioms ' + MODEL + ' verified_utc')
COMMON = 'schema_version phase run_id epoch session_name allow_colab_prover authorization_source ' + MODEL + ' timestamp_utc'
INFERENCE = LEAF + ' sanitized_ok prompt_sha256 worker_script_sha256'
COUNTS = 'candidates_returned candidates_attempted_compile candidates_statically_rejected candidates_verified'
BILLING = 'session_started_utc session_stopped_utc conservative_rate_mcu_per_hr session_cu_milli'


def ledger(entries, p, pub, recovery=False):
    prev, epoch, mode = '', 0, ''
    paid, contributors, workers = [], [], set()
    launches, retired, commitments = {}, set(), set()
    head_seq = integer(p['ledger_head_seq'], 1, len(rows(entries)))
    for seq, e in enumerate(entries, 1):
        ledger_entry(e, pub)
        require(e['run_id'] == p['run_id'] and e['seq'] == seq and e['prev_entry_sha256'] == prev, 'broken ledger chain')
        prev = sha(e)
        event = e['event']
        if seq == head_seq:
            same(prev, p['ledger_head_sha256'])
        if seq > head_seq:
            require(event in ('simplify_launch', 'simplify_rollback', 'recovery_preserved_proved'))
        if event == 'contributor_enrolled':
            require(epoch == 0 and e['role'] in ('formalizer', 'strategist') and e['family'] not in contributors)
            contributors.append(e['family'])
        elif event == 'epoch_reserved':
            require(e['epoch'] == epoch + 1 and e['role'] in ('fast_pass', 'blueprint_portfolio'))
            epoch, mode = e['epoch'], e['role']
        elif event in ('worker_launched', 'worker_retired', 'critic_reviewed'):
            require(e['family'] in contributors and e['epoch'] == epoch and epoch > 0)
            tab = e['controller_tab_id']
            if event == 'worker_launched':
                require(tab and tab not in launches)
                launches[tab] = (epoch, e['family'], e['role'])
            elif event == 'worker_retired':
                require(tab not in retired and launches[tab] == (epoch, e['family'], e['role']))
                retired.add(tab)
                workers.add((epoch, e['role']))
            else:
                require(mode == 'blueprint_portfolio' and tab in retired and tab not in commitments and
                        launches[tab] == (epoch, e['family'], 'critic') and e['family'] == p['prover_family'])
                commitments.add(tab)
        elif event in ('open_prover_attempt', 'colab_session_settled'):
            require(mode == 'blueprint_portfolio' and e['epoch'] == epoch and not e['family'] and e['role'] == 'leaf-prover')
            require(recovery or (epoch, 'formalizer') in workers, 'no production portfolio worker')
            paid.append((event, e['artifact_sha256'], e['controller_tab_id'], epoch))
        elif event == 'recovery_interrupted':
            require(recovery and seq == head_seq == len(entries) and e['epoch'] == epoch and not e['family'] and
                    not e['role'] and not e['controller_tab_id'], 'invalid recovery terminal')
        else:
            require(event in ('simplify_launch', 'simplify_rollback', 'recovery_preserved_proved'))
    same(sorted(contributors), sorted(p['contributing_families']))
    require(retired == launches.keys() and (entries[-1]['event'] == 'recovery_interrupted' if recovery else commitments))
    require(p['prover_family'] in ('google', 'openai', 'deepseek') and
            (contributors == [p['prover_family']] and p['strategist_family'] in ('', p['prover_family']) or
             sorted(contributors) == ['google', 'openai'] and p['prover_family'] == 'openai' and p['strategist_family'] == 'google'))
    return paid


GOEDEL_32B = ('Goedel-LM/Goedel-Prover-V2-32B', '851bf85d329b0f819e1a44db30e05d16e07d15c0')
PROFILES = {r[2]: r for r in (L4, T4, (*GOEDEL_32B, 'H100', 'fp8_per_tensor'), (*GOEDEL_32B, 'A100', 'bfloat16'))}


def model_tuple(r, field='model_repo', allow_uninitialized=False):
    identity = (r[field], r['model_revision_sha'], r['gpu'], r['effective_dtype'])
    profile = PROFILES.get(r['gpu'])
    require(identity == profile or (allow_uninitialized and profile and identity == (*profile[:3], 'uninitialized')), 'unknown model')
    return identity


def cascade_reason(r):
    gpu = r['gpu']
    reason = r.get('gpu_cascade_reason')
    if gpu == 'T4':
        require(reason == 'tier_8b_capacity_503', 'missing L4 capacity refusal')
    elif 'gpu_cascade_reason' in r:
        require(gpu == 'L4' and reason in ('tier_32b_unverified_preflight', 'tier_32b_capacity_503'), 'invalid GPU cascade')
    else:
        require(gpu in ('L4', 'H100', 'A100'))
    return reason


def inference_pin(r, current_only=False):
    identity = model_tuple(r)
    require(r['phase'] in ('intent', 'complete', 'interrupted') and
            (r['worker_script_sha256'] == WORKER_SHA or not current_only and identity != T4 and
             r['worker_script_sha256'] == LEGACY_W2_WORKER_SHA), 'worker pin mismatch')


def settlement(r):
    closed(r, COMMON+' '+BILLING+' egress_event_sha256', 'elapsed_ms gpu_cascade_reason elapsed_sec start_balance_mcu stop_balance_mcu')
    rate = integer(r['conservative_rate_mcu_per_hr'])
    require(r['phase'] == 'session_settled' and rate == {'L4': 3000, 'T4': 1500, 'A100': 15000, 'H100': 15000}[r['gpu']])
    cascade_reason(r)
    start, stop = stamp(r['session_started_utc']), stamp(r['session_stopped_utc'])
    elapsed = integer(r.get('elapsed_sec', 0))
    require(start <= stop <= stamp(r['timestamp_utc']) and elapsed == (stop - start + 999999999) // 10**9)
    debit = integer(r.get('start_balance_mcu', 0)) - integer(r.get('stop_balance_mcu', 0))
    return integer(r['session_cu_milli'], max(1, debit, (elapsed * rate + 3599) // 3600), 80000)


def verified_leaf(r, audits):
    h = r['local_audit_receipt_sha256']
    hex_hash(h)
    a = audits.pop(h+'.json')
    closed(a, RECEIPT)
    require(a['schema_version'] == 'ar.leaf_audit_receipt.v1' and sha(a) == h, 'unauthenticated leaf receipt')
    same(pick(a, 'run_id '+LEAF+' '+MODEL), pick(r, 'run_id '+LEAF+' '+MODEL))
    same(a['round'], r.get('round', 0))
    same(a['candidate_index'], r['selected_candidate_index'])
    require(a['isolated_passed'] is True and a['assembled_passed'] is True and
            integer(a['sorry_after']) == integer(a['sorry_before'], 1)-1 and stamp(a['verified_utc']) <= stamp(r['timestamp_utc']))
    axioms = rows(a['axioms'], 0)
    require(axioms == sorted(set(axioms)) and set(axioms) <= {'propext', 'Classical.choice', 'Quot.sound'})
    require(re.fullmatch(r'Solution/(?:Vault/)?[A-Za-z0-9_]+\.lean', a['assembled_file']))
    hex_hash(a['candidate_sha256'])
    hex_hash(a['assembled_file_sha256'])
    return pick({**a, 'local_audit_receipt_sha256': h, 'egress_event_sha256': r['egress_event_sha256']}, BINDING)


def replay_egress(events, audits, p, paid, winner=L4, recovery=False):
    require(type(audits) is dict and (recovery or audits))
    audits = audits.copy()
    sessions, settled, calls, models, commitments = {}, set(), {}, {}, []
    intervals = {}
    require(digest(b''.join(canonical(r)+b'\n' for r in rows(events))) == p['colab_egress_sha256'], 'changed egress log')
    for r in events:
        phase, name = r['phase'], r['session_name']
        require(r['schema_version'] == 'ar.colab_egress.v1' and r['run_id'] == p['run_id'] and
                re.fullmatch('ar-leaf-' + digest(p['run_id'].encode())[:8] + '-[a-z0-9]{8}', name) and
                (name not in settled or recovery and phase == 'interrupted'))
        require(r['allow_colab_prover'] is True and r['authorization_source'] in ('intake_opt_in', 'cli_flag'))
        identity = model_tuple(r, allow_uninitialized=recovery and phase == 'session_settled')
        cascade = cascade_reason(r)
        epoch = integer(r['epoch'], 1)
        if name not in sessions:
            require((recovery and phase == 'session_settled' and identity[3] == 'uninitialized') or
                    (phase == 'intent' and name.endswith('-' + r['call_id'][:8])))
        session = (epoch, identity, r['authorization_source'], cascade)
        require(sessions.setdefault(name, session) == session, 'session drift')
        model = models.setdefault(identity, {'calls': 0, 'paid': 0, 'bindings': []})
        when = stamp(r['timestamp_utc'])
        if winner == T4 and phase in ('intent', 'complete'):
            first, last = intervals.get(name, (when, when))
            require(last <= when, 'out-of-order inference')
            intervals[name] = first, when
        # The wire omits all zero integer fields except the selected index.
        for key in ('round elapsed_ms elapsed_sec start_balance_mcu stop_balance_mcu '+COUNTS).split():
            if key in r:
                integer(r[key], 1)
        if phase != 'intent':
            require(event_digest(r) == r['egress_event_sha256'], 'wrong event digest')
            if phase != 'interrupted':
                event = 'colab_session_settled' if phase == 'session_settled' else 'open_prover_attempt'
                commitments.append((event, r['egress_event_sha256'], name, epoch))
        if phase == 'session_settled':
            require(identity[3] == 'uninitialized' or any(c['session_name'] == name for c in calls.values()))
            model['paid'] += settlement(r)
            if name in intervals:
                first, last = intervals[name]
                require(stamp(r['session_started_utc']) <= first <= last <= stamp(r['session_stopped_utc']),
                        'inference outside paid session')
            settled.add(name)
            continue
        inference_pin(r, current_only=winner == T4)
        require(r['sanitized_ok'] is True and (recovery or phase != 'interrupted'))
        hex_hash(r['prompt_sha256'])
        hex_hash(r['goal_sha256'])
        call, round_no = r['call_id'], integer(r.get('round', 0), 0, 3)
        require(re.fullmatch('[a-z0-9]{8,32}', call) and re.fullmatch('b(?:0[1-9]|[1-9][0-9])', r['branch_id']))
        require(r['leaf_decl'].strip() and r['node_id'].strip() and integer(r['node_revision'], 1))
        prev = calls.get(call)
        calls[call] = r
        if prev:
            same(pick(r, LEAF+' session_name'), pick(prev, LEAF+' session_name'))
            require(stamp(prev['timestamp_utc']) <= stamp(r['timestamp_utc']))
        if phase == 'intent':
            closed(r, COMMON+' '+INFERENCE, 'round gpu_cascade_reason')
            require((not prev and round_no == 0) or (prev and prev['phase'] == 'complete' and
                    not prev.get('candidates_verified') and round_no == prev.get('round', 0)+1), 'reused or noncontiguous call')
            model['calls'] += 1
            continue
        require(prev and prev['phase'] == 'intent' and prev.get('round', 0) == round_no and
                prev['prompt_sha256'] == r['prompt_sha256'] and prev['worker_script_sha256'] == r['worker_script_sha256'])
        if phase == 'interrupted':
            closed(r, COMMON+' '+INFERENCE+' egress_event_sha256', 'round gpu_cascade_reason elapsed_ms orphan_receipt_sha256')
            if 'orphan_receipt_sha256' in r:
                h = r['orphan_receipt_sha256']
                orphan = audits[h + '.json']
                verified_leaf(dict(r, local_audit_receipt_sha256=h, selected_candidate_index=integer(orphan['candidate_index'])), audits)
            continue
        closed(r, COMMON+' '+INFERENCE+' egress_event_sha256',
               'round gpu_cascade_reason elapsed_ms selected_candidate_index local_audit_receipt_sha256 '+COUNTS)
        n, compiled = r.get('candidates_returned', 0), r.get('candidates_attempted_compile', 0)
        require(compiled + r.get('candidates_statically_rejected', 0) <= n)
        if r.get('candidates_verified'):
            require(r['candidates_verified'] == 1 and compiled > 0)
            integer(r['selected_candidate_index'], 0, n-1)
            if winner == T4:
                local = audits[r['local_audit_receipt_sha256'] + '.json']
                require(stamp(prev['timestamp_utc']) <= stamp(local['verified_utc']), 'audit predates inference')
            model['bindings'].append(verified_leaf(r, audits))
        else:
            require('selected_candidate_index' not in r and 'local_audit_receipt_sha256' not in r)
    require(not audits and settled == sessions.keys() and all(r['phase'] != 'intent' for r in calls.values()), 'unfinished session')
    require(commitments == paid and len(set(commitments)) == len(paid), 'ledger/egress mismatch')
    seen = []
    for m in rows(p['open_prover_models']):
        closed(m, 'model_id model_revision_sha gpu effective_dtype calls verified_leaves cumulative_cu_milli cumulative_cu verified_leaf_bindings')
        key = model_tuple(m, 'model_id', allow_uninitialized=recovery)
        seen.append(key)
        evidence = models[key]
        same(m['calls'], evidence['calls'])
        same(m['cumulative_cu_milli'], evidence['paid'])
        require(type(m['cumulative_cu']) in (int, float) and m['cumulative_cu'] == evidence['paid']/1000)
        bindings = sorted(evidence['bindings'], key=lambda b: b['egress_event_sha256'])
        same(m['verified_leaves'], len(bindings))
        same(m['verified_leaf_bindings'], bindings)
    require(seen == sorted(models))
    if not recovery:
        require(winner in models and any(b['leaf_decl'].split('.')[-1] == TARGET and b['goal_sha256'] == GOAL_SHA
                                         for b in models[winner]['bindings']), 'no verified fixture leaf')
    return models


LIVE_INPUT = 'command run_id json_file_sha256 lean_source_sha256 baseline_tactics_verified_failing sessions'
RUN_FILES = ' proof_envelope leaf_audits colab_egress run_ledger pipeline_check'


def live_leaf(g, pub, t4=False):
    closed(g, LIVE_INPUT + RUN_FILES + (' problem_id audit_receipt' if t4 else ''))
    raw = read(FIXTURE)
    fixture = decode(raw)
    require(g['command'] == 'proof-run' and digest(raw) == g['json_file_sha256'] == FIXTURE_SHA and
            digest(fixture['lean_source'].encode()) == fixture['lean_source_sha256'] == g['lean_source_sha256'] == SOURCE_SHA and
            fixture['target_decl'] == TARGET and digest(read(ROOT / 'scripts/ar-colab-worker.py')) == WORKER_SHA, 'fixture or worker drift')
    same(g['baseline_tactics_verified_failing'], fixture['baseline_tactics_verified_failing'])
    env = g['proof_envelope']
    closed(env, 'provenance signature')
    p = env['provenance']
    closed(p, PROVENANCE)
    require(p['schema_version'] == 'ar.proof_provenance.v2' and p['engine_version'] == (T4_VERSION if t4 else VERSION) and p['authoritative'] is True and
            p['run_id'] == g['run_id'] and p['stage_4_mode'] == 'blueprint_portfolio' and p['status'] == 'proved')
    for key, value in p.items():
        if key.endswith('_sha256') and not (key in ('barrier_report_sha256', 'citations_trace_sha256') and value == ''):
            hex_hash(value)
    verify_signature(pub, 'proof-meta', p, env['signature'])
    paid = ledger(g['run_ledger'], p, pub)
    models = replay_egress(g['colab_egress'], g['leaf_audits'], p, paid, T4 if t4 else L4)
    if t4:
        check_commit_times(g)
        winning_audit(g['audit_receipt'], p, models[T4]['bindings'])
    same(g['pipeline_check'], {'command': 'pipeline-check --through-stage 5', 'run_id': g['run_id'], 'proof_envelope_sha256': sha(env),
                               'report': {'mode': 'live', 'status': 'PASS', 'through_stage': 5}})
    closed(g['sessions'], 'normal_exit' if t4 else 'normal_exit sigterm_recovery')
    for case, inventory in g['sessions'].items():
        expected = {'before': [], 'after': [], 'orphan_sessions': 0}
        if case == 'sigterm_recovery':
            expected.update(signal='SIGTERM', recover_exit_code=0)
        same(inventory, expected)


def check_lag(g):
    # Replay the actual fixed-point A -> B -> C overlap, not a claimed boolean.
    closed(g, 'run_a run_b run_c')
    a, b, c = g['run_a'], g['run_b'], g['run_c']
    closed(a, 'run_id settled_sec unbilled_mcu')
    closed(b, 'run_id start_sec settled_sec start_prior_lag_mcu first_balance_mcu first_rejected start_balance_mcu stop_balance_mcu settled_mcu unbilled_mcu')
    closed(c, 'run_id start_sec balance_mcu prior_lag_mcu reserve_rejected provisions')
    require([a['run_id'], b['run_id'], c['run_id']] == ['run-A', 'run-B', 'run-C'])
    require(integer(a['settled_sec']) <= integer(b['start_sec']) < integer(b['settled_sec']) < a['settled_sec']+300 <=
            integer(c['start_sec']) < b['settled_sec']+300)
    prior = integer(a['unbilled_mcu'], 1)
    require(integer(b['start_prior_lag_mcu']) == prior and b['first_rejected'] is True and
            54000 < integer(b['first_balance_mcu']) <= 54000+prior < integer(b['start_balance_mcu']))
    drop = b['start_balance_mcu'] - integer(b['stop_balance_mcu'])
    require(0 < drop <= integer(b['settled_mcu'], 1))
    unpaid = b['settled_mcu'] - max(0, drop-prior)
    require(integer(b['unbilled_mcu'], 1) == unpaid == integer(c['prior_lag_mcu']) and
            54000 < integer(c['balance_mcu']) <= 54000+unpaid and c['reserve_rejected'] is True)
    integer(c['provisions'], 0, 0)


def matrix_replay(g, revision):
    closed(g, 'matrix rejected_routes recovery account_lag watchdog tamper_rejections v2_import host_lean_race venv_pytest range_hygiene archival_replay')
    routes = {'STANDARD_openai': ['openai'], 'STANDARD_deepseek': ['deepseek'], 'MOONSHOT': ['google', 'openai']}
    same(g['matrix'], {k: {'contributors': v, 'pc_clean': sorted(FAMILIES-set(v))} for k, v in routes.items()})
    same(g['rejected_routes'], ['STANDARD_mixed_deepseek', 'MOONSHOT_deepseek', 'MOONSHOT_single_family', 'insufficient_pc'])
    r = g['recovery']
    closed(r, 'admission_age_hours recover_invocations model_launches duplicate_terminals critic_without_ledger complete_without_ledger intent_without_complete crash_after_interrupted orphan_receipt_sha256 inflight_settled paid_before_first_intent reused_session')
    integer(r['admission_age_hours'], 25)
    integer(r['recover_invocations'], 2)
    integer(r['model_launches'], 0, 0)
    integer(r['duplicate_terminals'], 0, 0)
    for k in ('critic_without_ledger', 'complete_without_ledger', 'intent_without_complete', 'crash_after_interrupted', 'inflight_settled'):
        require(r[k] is True)
    hex_hash(r['orphan_receipt_sha256'])
    pre = r['paid_before_first_intent']
    closed(pre, 'effective_dtype calls session_cu_milli session_settled')
    require(pre['effective_dtype'] == 'uninitialized' and pre['session_settled'] is True)
    integer(pre['calls'], 0, 0)
    integer(pre['session_cu_milli'], 1)
    reuse = r['reused_session']
    closed(reuse, 'leaves settlements session_cu_milli cumulative_cu_milli')
    integer(reuse['leaves'], 2)
    integer(reuse['settlements'], 1, 1)
    same(reuse['cumulative_cu_milli'], integer(reuse['session_cu_milli'], 1))
    check_lag(g['account_lag'])
    same(g['watchdog'], {'completed_mcu': 26000, 'inflight_mcu': 3700, 'margin_mcu': 400, 'cap_mcu': 30000, 'stopped': True})
    same(sorted(rows(g['tamper_rejections'])), sorted(TAMPERS))
    closed(g['v2_import'], 'inherited_models destination_attempts')
    integer(g['v2_import']['inherited_models'], 1)
    integer(g['v2_import']['destination_attempts'], 0, 0)
    for key in ('host_lean_race', 'venv_pytest'):
        suite = g[key]
        closed(suite, 'exit_code tests skipped')
        integer(suite['exit_code'], 0, 0)
        integer(suite['tests'], 1)
        integer(suite['skipped'], 0, 0)
    hygiene = g['range_hygiene']
    closed(hygiene, 'base_sha head_sha violations')
    hex_hash(hygiene['base_sha'], 40)
    require(hygiene['base_sha'] != revision and hygiene['head_sha'] == revision)
    integer(hygiene['violations'], 0, 0)
    inventory = set()
    for run in rows(g['archival_replay']):
        closed(run, 'run_id through_stage archive_manifest_sha256 tree_sha256_before tree_sha256_after passed')
        min_stage = 3 if run['run_id'] == 'moonshot-tuza-1981' else 4
        integer(run['through_stage'], min_stage, 7)
        hex_hash(run['archive_manifest_sha256'])
        hex_hash(run['tree_sha256_before'])
        require(run['passed'] is True and run['tree_sha256_before'] == run['tree_sha256_after'], 'failed or mutated archive')
        require(run['run_id'] not in inventory, 'duplicate archive')
        inventory.add(run['run_id'])
    require(inventory == ARCHIVES, 'incomplete archive inventory')


def evaluate(gates, revision, policy):
    closed(gates, GATES)
    hex_hash(revision, 40)
    # Only the checkout may be the final release; Wave 2 evidence stays pinned to dev2.
    require(read(ROOT / 'VERSION').decode().strip() in (VERSION, '0.5.0'), 'stale engine')
    pub = base64.b64decode(policy['sweep_pub'], validate=True)
    fast_pass(gates[GATES[0]])
    privacy(gates[GATES[1]])
    critic(gates[GATES[2]], pub, policy)
    live_leaf(gates[GATES[3]], pub)
    live = gates[GATES[3]]
    for item in gates[GATES[2]]['revisions']:
        if item['review']['run_id'] == live['run_id']:
            entry = item['ledger_entry']
            same(live['run_ledger'][entry['seq']-1], entry)
    matrix_replay(gates[GATES[4]], revision)
    return {'schema_version': SCHEMA, 'engine_version': VERSION, 'git_head_sha': revision, 'passed': True, 'gates': gates}


def validate_manifest(data, revision, policy):
    closed(data, 'schema_version engine_version git_head_sha passed gates')
    require(data['schema_version'] == SCHEMA and data['engine_version'] == VERSION and data['git_head_sha'] == revision, 'stale manifest')
    result = evaluate(data['gates'], revision, policy)
    same(data['passed'], result['passed'])
    return result


def canonical_file(path):
    raw = read(path)
    value = decode(raw)
    require(canonical(value) == raw, 'noncanonical proof artifact')
    return value


def jsonl(path):
    raw = read(path)
    records = [decode(line) for line in raw.splitlines()]
    require(raw == b''.join(canonical(r)+b'\n' for r in records), 'noncanonical proof log')
    return records


def collect(args, revision):
    gates = {}
    for name in GATES:
        item = decode(read(args.evidence_dir / (name+'.json')))
        closed(item, 'git_head_sha evidence')
        require(item['git_head_sha'] == revision, 'stale gate evidence')
        gates[name] = item['evidence']
    g = gates[GATES[3]]
    closed(g, 'command run_id json_file_sha256 lean_source_sha256 baseline_tactics_verified_failing sessions')
    run = args.run_dir or args.evidence_dir / 'live'
    stage = run / '04_proof'
    audits = stage / 'leaf_audits'
    require(not stage.is_symlink() and not audits.is_symlink())
    env = canonical_file(stage / 'proof_provenance.json')
    g.update(proof_envelope=env, colab_egress=jsonl(stage / 'colab_egress.jsonl'), run_ledger=jsonl(stage / 'run_ledger.jsonl'),
             leaf_audits={f.name: canonical_file(f) for f in audits.iterdir()})
    version = subprocess.check_output([args.binary, 'version'], cwd=ROOT, timeout=10, stderr=subprocess.DEVNULL)
    require(version.decode().strip() == f'autoresearcher {VERSION} ({revision})', 'wrong candidate binary')
    report = subprocess.check_output([args.binary, 'pipeline-check', '--through-stage', '5', '--json', '--run-dir', run.resolve(),
                                      '--clearance-policy', args.clearance_policy.resolve()], cwd=ROOT, timeout=180, stderr=subprocess.DEVNULL)
    require(sha(env) == digest(read(stage / 'proof_provenance.json')), 'generation changed during replay')
    g['pipeline_check'] = {'command': 'pipeline-check --through-stage 5', 'run_id': g['run_id'],
                           'proof_envelope_sha256': sha(env), 'report': decode(report)}
    return gates


def check_commit_times(g):
    commits = {e['artifact_sha256']: e for e in g['run_ledger'] if e['event'] in ('open_prover_attempt', 'colab_session_settled')}
    for row in g['colab_egress']:
        if row['phase'] in ('complete', 'session_settled'):
            same(commits[row['egress_event_sha256']]['timestamp_utc'], row['timestamp_utc'])


def winning_audit(a, p, bindings):
    closed(a, 'schema_version status failure_code challenge_path challenge_sha256 solution_files lean_version '
           'target_decl challenge_decl resolved_proof_decl resolved_goal_decl axioms sorry_count comparator_pass '
           'leanchecker_pass sandbox_enforced sandbox_backend elapsed_ms timestamp_utc')
    require(sha(a) == p['audit_receipt_sha256'] and a['challenge_sha256'] == p['challenge_sha256'] and
            a['schema_version'] == 'ar-v6.audit.v1' and a['status'] == 'verified' and a['failure_code'] == '' and
            a['sandbox_backend'] == 'bwrap-unshare-net' and re.search(r'\b4\.35\.', a['lean_version']) and
            all(a[k] is True for k in ('sandbox_enforced', 'comparator_pass', 'leanchecker_pass')), 'unverified parent')
    integer(a['sorry_count'], 0, 0)
    integer(a['elapsed_ms'])
    stamp(a['timestamp_utc'])
    require(set(rows(a['axioms'], 0)) <= {'Classical.choice', 'Quot.sound', 'propext'})
    target, proof, goal = a['target_decl'], a['resolved_proof_decl'], a['challenge_decl']
    require(target and target == target.strip() and
            (proof == target if '.' in target else proof == target or (proof.startswith('Solution.') and proof.endswith('.' + target))) and
            goal and goal == goal.strip() and
            (a['resolved_goal_decl'] == goal if '.' in goal else a['resolved_goal_decl'] in (goal, 'Challenge.' + goal)))
    files = {}
    for f in rows(a['solution_files']):
        closed(f, 'path sha256 loc')
        require(re.fullmatch(r'Solution/(?:Vault/)?[A-Za-z0-9_]+\.lean', f['path']) and f['path'] not in files)
        hex_hash(f['sha256'])
        integer(f['loc'], 1)
        files[f['path']] = f['sha256']
    require(any(b['goal_sha256'] == GOAL_SHA and b['leaf_decl'].split('.')[-1] == TARGET and
                files.get(b['assembled_file']) == b['assembled_file_sha256'] for b in bindings), 'unbound T4 audit')


REFUSAL = ('schema_version run_id problem_id epoch attempt session_name attempted_tier attempted_gpu next_cascade_reason '
           'zero_assignments_pre_stop zero_assignments_post_stop balance_unchanged timestamp_utc')
REFUSAL_ROUTES = {'H100': ('tier_32b', 'tier_32b_gpu_capacity_503'), 'A100': ('tier_32b', 'tier_32b_capacity_503'),
                  'L4': ('tier_8b', 'tier_8b_capacity_503'), 'T4': ('tier_t4', 'tier_t4_capacity_503')}


def refusal_observation(records, g):
    first = next(r for r in g['colab_egress'] if r['gpu'] == 'T4')
    require(re.fullmatch(r'[a-zA-Z0-9][a-zA-Z0-9_.-]{0,127}', g['problem_id']))
    reserved = {e['epoch']: stamp(e['timestamp_utc']) for e in g['run_ledger'] if e['event'] == 'epoch_reserved'}
    seen = set()
    for o in rows(records):
        closed(o, REFUSAL)
        same(pick(o, 'run_id problem_id'), pick(g, 'run_id problem_id'))
        name, gpu = o['session_name'], o['attempted_gpu']
        require(o['schema_version'] == 'ar.colab_refusal.v1' and
                re.fullmatch('ar-leaf-' + digest(g['run_id'].encode())[:8] + '-[a-z0-9]{8}', name) and
                (o['attempted_tier'], o['next_cascade_reason']) == REFUSAL_ROUTES[gpu] and
                o['zero_assignments_pre_stop'] is o['zero_assignments_post_stop'] is o['balance_unchanged'] is True)
        integer(o['attempt'], 1, 4)
        key = (name, integer(o['epoch'], 1), o['attempted_tier'], gpu)
        require(key not in seen, 'duplicate refusal')
        seen.add(key)
        when = stamp(o['timestamp_utc'])
        require(when >= reserved[o['epoch']], 'refusal predates epoch')
        if name == first['session_name'] and o['epoch'] == first['epoch']:
            require(when <= stamp(first['timestamp_utc']) and gpu != 'T4', 'stale refusal')
    require((first['session_name'], first['epoch'], 'tier_8b', 'L4') in seen, 'missing L4 refusal')


RECOVERY_INPUT = ('run_id session_name command before after orphan_sessions signal signal_utc recover_exit_code '
                  'repeat_recover_exit_code first_ledger_sha256 first_cu_state_sha256 repeat_launches repeat_charge_mcu')


def recovery_t4(g, pub):
    closed(g, RECOVERY_INPUT + RUN_FILES + ' lease_count inflight_session cu_state')
    name = g['session_name']
    same(pick(g, 'command before after signal inflight_session'),
         dict(command='colab sessions', before=[name], after=[], signal='SIGTERM', inflight_session=None))
    for k in ('orphan_sessions', 'recover_exit_code', 'repeat_recover_exit_code', 'lease_count', 'repeat_launches', 'repeat_charge_mcu'):
        integer(g[k], 0, 0)
    env = g['proof_envelope']
    closed(env, 'provenance signature')
    p = env['provenance']
    closed(p, PROVENANCE.replace(' critic_reviews_sha256', ''), 'critic_reviews_sha256')
    require(p['schema_version'] == 'ar.proof_provenance.v2' and p['engine_version'] == T4_VERSION and
            p['run_id'] == g['run_id'] and p['authoritative'] is True and p['stage_4_mode'] == 'blueprint_portfolio' and
            p['status'] == 'interrupted' and p['audit_receipt_sha256'] == p['simplify_receipt_sha256'] == p['barrier_report_sha256'] == '')
    for k, value in p.items():
        if k.endswith('_sha256') and k not in ('audit_receipt_sha256', 'simplify_receipt_sha256', 'barrier_report_sha256'):
            if k != 'citations_trace_sha256' or value != '':
                hex_hash(value)
    verify_signature(pub, 'proof-meta', p, env['signature'])
    entries, events = g['run_ledger'], g['colab_egress']
    paid = ledger(entries, p, pub, recovery=True)
    models = replay_egress(events, g['leaf_audits'], p, paid, T4, recovery=True)
    bill, = [r for r in events if r['phase'] == 'session_settled']
    require(bill['session_name'] == name and bill['gpu'] == 'T4' and bill['epoch'] == entries[-1]['epoch'])
    require(stamp(bill['session_started_utc']) <= stamp(g['signal_utc']) <= stamp(bill['session_stopped_utc']) <=
            stamp(bill['timestamp_utc']) <= stamp(entries[-1]['timestamp_utc']), 'signal outside paid interval')
    check_commit_times(g)
    if bill['effective_dtype'] == 'float16':
        require(models[T4]['calls'] > 0 and any(r['phase'] == 'complete' for r in events))
    else:
        require(len(events) == 1)
    state = g['cu_state']
    closed(state, 'schema_version completed_sessions_mcu high_water_total_mcu')
    require(state['schema_version'] == 'ar.colab_cu_state.v1' and integer(state['high_water_total_mcu']) >=
            integer(state['completed_sessions_mcu'], 1) == bill['session_cu_milli'])
    same(sha(state), g['first_cu_state_sha256'])
    same(digest(b''.join(canonical(e) + b'\n' for e in entries)), g['first_ledger_sha256'])
    same(g['pipeline_check'], {'command': 'pipeline-check --through-stage 4', 'run_id': g['run_id'],
                               'proof_envelope_sha256': sha(env), 'report': {'mode': 'live', 'status': 'PASS', 'through_stage': 4}})


def binary_digest(path):
    # Check the file mode here; candidate_version separately exercises exec.
    # Offline test artifacts can reside on a noexec temporary filesystem.
    require(path.is_file() and not path.is_symlink() and path.stat().st_mode & 0o111)
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def validate_manifest_t4(data, revision, policy, binary):
    closed(data, 'schema_version engine_version git_head_sha binary_version binary_sha256 gates passed')
    hex_hash(revision, 40)
    require(data['schema_version'] == T4_SCHEMA and data['engine_version'] == T4_VERSION == read(ROOT/'VERSION').decode().strip()
            and data['git_head_sha'] == revision and data['binary_version'] == f'autoresearcher {T4_VERSION} ({revision})'
            and data['binary_sha256'] == binary_digest(binary) and data['passed'] is True, 'stale T4 candidate')
    gates = data['gates']
    closed(gates, T4_GATES)
    live, refusals, interrupted = (gates[k] for k in T4_GATES)
    pub = base64.b64decode(policy['sweep_pub'], validate=True)
    live_leaf(live, pub, t4=True)
    refusal_observation(refusals, live)
    require(live['run_id'] != interrupted['run_id'])
    recovery_t4(interrupted, pub)
    return data


def collect_t4_run(args, revision, run, through):
    require(run and run.is_dir() and not run.is_symlink())
    gate = T4_GATES[0 if through == 5 else 2]
    item = decode(read(args.evidence_dir_t4 / (gate + '.json')))
    closed(item, 'git_head_sha evidence')
    same(item['git_head_sha'], revision)
    g = item['evidence']
    closed(g, LIVE_INPUT if through == 5 else RECOVERY_INPUT)
    stage = run / '04_proof'
    audits = stage / 'leaf_audits'
    require(not stage.is_symlink() and not audits.is_symlink())
    env = canonical_file(stage / 'proof_provenance.json')
    same(g['run_id'], env['provenance']['run_id'])
    g.update(proof_envelope=env, colab_egress=jsonl(stage / 'colab_egress.jsonl'), run_ledger=jsonl(stage / 'run_ledger.jsonl'),
             leaf_audits={f.name: canonical_file(f) for f in audits.iterdir()} if audits.exists() else {})
    if through == 5:
        problem = decode(read(run / '01_intake/problem.json'))
        require(problem['run_id'] == g['run_id'] and problem['challenge_sha256'] == env['provenance']['challenge_sha256'])
        g.update(problem_id=problem['problem_id'], audit_receipt=canonical_file(run / '05_verify/audit-receipt.json'))
    else:
        state = canonical_file(stage / '.colab_cu_state.json')
        leases = STATE / 'colab-leases'
        require(leases.is_dir() and not leases.is_symlink())
        g.update(cu_state=state, inflight_session=state.get('inflight_session'), lease_count=len(list(leases.iterdir())))
    report = subprocess.check_output([args.binary, 'pipeline-check', '--through-stage', str(through), '--json', '--run-dir', run.resolve(),
                                      '--clearance-policy', args.clearance_policy.resolve()], cwd=ROOT, timeout=180, stderr=subprocess.DEVNULL)
    same(sha(env), digest(read(stage / 'proof_provenance.json')))
    g['pipeline_check'] = dict(command=f'pipeline-check --through-stage {through}', run_id=g['run_id'],
                               proof_envelope_sha256=sha(env), report=decode(report))
    return g


def candidate_version(binary, revision):
    version = subprocess.check_output([binary, 'version'], cwd=ROOT, timeout=10, stderr=subprocess.DEVNULL).decode().strip()
    same(version, f'autoresearcher {T4_VERSION} ({revision})')
    return version


def collect_t4(args, revision):
    pin = binary_digest(args.binary)
    version = candidate_version(args.binary, revision)
    live = collect_t4_run(args, revision, args.run_dir, 5)
    refusals = jsonl(args.run_dir / '04_proof/colab_refusals.jsonl')
    recovery = collect_t4_run(args, revision, args.recovery_run_dir, 4)
    return dict(schema_version=T4_SCHEMA, engine_version=T4_VERSION, git_head_sha=revision, binary_version=version,
                binary_sha256=pin, passed=True, gates=dict(zip(T4_GATES, (live, refusals, recovery), strict=True)))


def save(path, result):
    path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as tmp:
        try:
            tmp.write(canonical(result)+b'\n')
            tmp.flush()
            os.fsync(tmp.fileno())
            os.replace(tmp.name, path)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--validate-manifest', type=Path)
    mode.add_argument('--evidence-dir', type=Path)
    mode.add_argument('--evidence-dir-t4', type=Path)
    mode.add_argument('--validate-manifest-t4', type=Path)
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--recovery-run-dir', type=Path)
    parser.add_argument('--binary')
    parser.add_argument('--clearance-policy', type=Path, default=STATE/'trust/clearance-policy.json')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args(argv)
    try:
        revision = head()
        policy = decode(read(args.clearance_policy))
        if args.evidence_dir_t4 or args.validate_manifest_t4:
            args.binary = Path(args.binary).absolute() if args.binary else ROOT / 'bin/autoresearcher'
            if args.evidence_dir_t4:
                data = collect_t4(args, revision)
                args.out = args.out or STATE/'v050-t4-fallback/T4_ACCEPTANCE_MANIFEST.json'
            else:
                data = decode(read(args.validate_manifest_t4))
                same(data['binary_sha256'], binary_digest(args.binary))
                same(data['binary_version'], candidate_version(args.binary, revision))
            result = validate_manifest_t4(data, revision, policy, args.binary)
        elif args.validate_manifest:
            result = validate_manifest(decode(read(args.validate_manifest)), revision, policy)
        else:
            args.binary = args.binary or 'autoresearcher'
            result = evaluate(collect(args, revision), revision, policy)
            args.out = args.out or STATE/'v050-w2-acceptance/ACCEPTANCE_MANIFEST.json'
        require(head() == revision, 'candidate moved')
        if args.out:
            save(args.out, result)
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, IndexError, AttributeError, OverflowError, RecursionError):
        # No raw paths, review text, command output or private tokens in diagnostics.
        print('Wave 2 rejected: invalid, stale or missing evidence', file=sys.stderr)
        return 1
    print('Wave 2 PASS', revision)
    return 0


if __name__ == '__main__':
    sys.exit(main())
