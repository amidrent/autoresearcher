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
WORKER_SHA = 'befd2f6d576134672adcd8332c8fb8c9f856a384109dab23f211d5bc77c7e28d'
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


def ledger(entries, p, pub):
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
            require((epoch, 'formalizer') in workers, 'no production portfolio worker')
            paid.append((event, e['artifact_sha256'], e['controller_tab_id'], epoch))
        else:
            require(event in ('simplify_launch', 'simplify_rollback', 'recovery_preserved_proved'))
    same(sorted(contributors), sorted(p['contributing_families']))
    require(commitments and retired == launches.keys())
    require(p['prover_family'] in ('google', 'openai', 'deepseek') and
            (contributors == [p['prover_family']] and p['strategist_family'] in ('', p['prover_family']) or
             sorted(contributors) == ['google', 'openai'] and p['prover_family'] == 'openai' and p['strategist_family'] == 'google'))
    return paid


def model_tuple(r, field='model_repo'):
    identity = (r[field], r['model_revision_sha'], r['gpu'], r['effective_dtype'])
    if identity != L4:
        require(identity[:2] == ('Goedel-LM/Goedel-Prover-V2-32B', '851bf85d329b0f819e1a44db30e05d16e07d15c0') and
                identity[2] in ('H100', 'A100') and identity[3] in ('bfloat16', 'fp8_per_tensor'), 'unknown model')
    return identity


def settlement(r):
    closed(r, COMMON+' '+BILLING+' egress_event_sha256', 'elapsed_ms gpu_cascade_reason elapsed_sec start_balance_mcu stop_balance_mcu')
    rate = integer(r['conservative_rate_mcu_per_hr'])
    require(rate == (3000 if r['gpu'] == 'L4' else 15000))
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


def replay_egress(events, audits, p, paid):
    require(type(audits) is dict and audits)
    audits = audits.copy()
    sessions, settled, calls, models, commitments = {}, set(), {}, {}, []
    require(digest(b''.join(canonical(r)+b'\n' for r in rows(events))) == p['colab_egress_sha256'], 'changed egress log')
    for r in events:
        phase, name = r['phase'], r['session_name']
        require(r['schema_version'] == 'ar.colab_egress.v1' and r['run_id'] == p['run_id'] and
                re.fullmatch(r'ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}', name) and name not in settled)
        require(r['allow_colab_prover'] is True and r['authorization_source'] in ('intake_opt_in', 'cli_flag'))
        identity = model_tuple(r)
        cascade = r.get('gpu_cascade_reason', '')
        if 'gpu_cascade_reason' in r:
            require(identity == L4 and cascade in ('tier_32b_unverified_preflight', 'tier_32b_capacity_503'))
        epoch = integer(r['epoch'], 1)
        if name not in sessions:
            require(phase == 'intent' and name == 'ar-leaf-'+digest(p['run_id'].encode())[:8]+'-'+r['call_id'][:8])
        session = (epoch, identity, r['authorization_source'], cascade)
        require(sessions.setdefault(name, session) == session, 'session drift')
        model = models.setdefault(identity, {'calls': 0, 'paid': 0, 'bindings': []})
        stamp(r['timestamp_utc'])
        # The wire omits all zero integer fields except the selected index.
        for key in ('round elapsed_ms elapsed_sec start_balance_mcu stop_balance_mcu '+COUNTS).split():
            if key in r:
                integer(r[key], 1)
        if phase != 'intent':
            require(event_digest(r) == r['egress_event_sha256'], 'wrong event digest')
            event = 'colab_session_settled' if phase == 'session_settled' else 'open_prover_attempt'
            commitments.append((event, r['egress_event_sha256'], name, epoch))
        if phase == 'session_settled':
            require(any(c['session_name'] == name for c in calls.values()))
            model['paid'] += settlement(r)
            settled.add(name)
            continue
        require(phase in ('intent', 'complete') and r['sanitized_ok'] is True and r['worker_script_sha256'] == WORKER_SHA)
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
        closed(r, COMMON+' '+INFERENCE+' egress_event_sha256',
               'round gpu_cascade_reason elapsed_ms selected_candidate_index local_audit_receipt_sha256 '+COUNTS)
        require(prev and prev['phase'] == 'intent' and prev.get('round', 0) == round_no and prev['prompt_sha256'] == r['prompt_sha256'])
        n, compiled = r.get('candidates_returned', 0), r.get('candidates_attempted_compile', 0)
        require(compiled + r.get('candidates_statically_rejected', 0) <= n)
        if r.get('candidates_verified'):
            require(r['candidates_verified'] == 1 and compiled > 0)
            integer(r['selected_candidate_index'], 0, n-1)
            model['bindings'].append(verified_leaf(r, audits))
        else:
            require('selected_candidate_index' not in r and 'local_audit_receipt_sha256' not in r)
    require(not audits and settled == sessions.keys() and all(r['phase'] == 'complete' for r in calls.values()), 'unfinished session')
    require(commitments == paid and len(set(commitments)) == len(paid), 'ledger/egress mismatch')
    seen = []
    for m in rows(p['open_prover_models']):
        closed(m, 'model_id model_revision_sha gpu effective_dtype calls verified_leaves cumulative_cu_milli cumulative_cu verified_leaf_bindings')
        key = model_tuple(m, 'model_id')
        seen.append(key)
        evidence = models[key]
        same(m['calls'], evidence['calls'])
        same(m['cumulative_cu_milli'], evidence['paid'])
        require(type(m['cumulative_cu']) in (int, float) and m['cumulative_cu'] == evidence['paid']/1000)
        bindings = sorted(evidence['bindings'], key=lambda b: b['egress_event_sha256'])
        same(m['verified_leaves'], len(bindings))
        same(m['verified_leaf_bindings'], bindings)
    require(seen == sorted(models) and L4 in models and any(
        b['leaf_decl'].split('.')[-1] == TARGET and b['goal_sha256'] == GOAL_SHA for b in models[L4]['bindings']),
        'no verified L4 fixture leaf')


def live_leaf(g, pub):
    closed(g, 'command run_id json_file_sha256 lean_source_sha256 baseline_tactics_verified_failing proof_envelope leaf_audits colab_egress run_ledger pipeline_check sessions')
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
    require(p['schema_version'] == 'ar.proof_provenance.v2' and p['engine_version'] == VERSION and p['authoritative'] is True and
            p['run_id'] == g['run_id'] and p['stage_4_mode'] == 'blueprint_portfolio' and p['status'] == 'proved')
    for key, value in p.items():
        if key.endswith('_sha256') and not (key in ('barrier_report_sha256', 'citations_trace_sha256') and value == ''):
            hex_hash(value)
    verify_signature(pub, 'proof-meta', p, env['signature'])
    paid = ledger(g['run_ledger'], p, pub)
    replay_egress(g['colab_egress'], g['leaf_audits'], p, paid)
    same(g['pipeline_check'], {'command': 'pipeline-check --through-stage 5', 'run_id': g['run_id'], 'proof_envelope_sha256': sha(env),
                               'report': {'mode': 'live', 'status': 'PASS', 'through_stage': 5}})
    closed(g['sessions'], 'normal_exit sigterm_recovery')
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
    parser.add_argument('--run-dir', type=Path)
    parser.add_argument('--binary', default='autoresearcher')
    parser.add_argument('--clearance-policy', type=Path, default=STATE/'trust/clearance-policy.json')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args(argv)
    try:
        revision = head()
        policy = decode(read(args.clearance_policy))
        if args.validate_manifest:
            result = validate_manifest(decode(read(args.validate_manifest)), revision, policy)
        else:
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
