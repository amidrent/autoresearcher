#!/usr/bin/env python3
"""Collect or replay the frozen v0.5.0 D-118 release evidence. Never launch provers.

Collection: --evidence-dir DIR --evidence-sha256 PIN [--runs-dir RUNS]
  PIN is the independent controller's SHA-256 of DIR/measurements.json, not a
  checksum supplied by the run. That closed file contains identity (engine_version,
  git_head_sha, binary_sha256, policy_sha256 of canonical policy JSON), case1
  (tree_sha256 of DIR/w1, a complete ar-w1-eval.py output), case2a, case2b,
  case3, case4 and universal.
  Each proof case pins run_id and proof_envelope_sha256 plus the measurements
  checked below (wall times, observed semantic query and result hashes, CU
  recovery and Vault slug). For each signal, pin a distinct interrupted run
  (run_id, proof_envelope_sha256), the controller's signal_utc and the observed
  session inventory. Collection checks these against Stage 4, the signed ledger
  and the actual settlement. It replays the queries against the signed index,
  measures both Quasar trees with the checkout's Go implementation,
  checks the CU boundary and reads live `colab usage` and `colab sessions`.
  No run may supply public fingerprints, a kernel report or a CLI exit code
  in lieu of these checks. See engine/tests/test_v050_eval.py for input shape.
  RUNS defaults to DIR/runs. Supply DIR/archive-manifest.json and, where needed,
  DIR/legacy/<id>.json. The checker reads actual runs, verifies the candidate
  binary, calls pipeline-check, replays Lean probes, table-check and export-docx,
  and compares pre/post archive inventories. No evidence can select an executable.

Replay: --validate-manifest FILE --evidence-sha256 PIN
  PIN is now the receipt SHA-256 printed by successful collection, retained
  outside the manifest. This authenticates even unsigned host measurements and
  CLI reports. Replay rechecks the joins and signatures against external trust,
  remeasures the embedded, audit-bound Quasar sources and CU boundary with Go,
  and reruns the local kernel probes in the pinned Lean sandbox. It neither
  refreshes admission nor grants compute authority.
"""

import argparse
import base64
from collections import Counter
from datetime import datetime, timezone
from graphlib import TopologicalSorter
import hashlib
import importlib.util
import math
import os
from pathlib import Path
import re
import runpy
import shutil
import stat
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / 'docs/plans/v050/fixtures'
STATE = Path.home() / '.local/state/autoresearcher'
SCHEMA = 'ar.v050_acceptance_manifest.v1'
VERSION = '0.5.0'
BASELINE = 'fe4f429a8fc025f4545b367d0ce6bb10167dad10'
CLAY = 'Clay BSD (historical reference only): 226/230 = 98.3%'
FALSIFIER = '973f8a9a7b91a2a6b212f20f2c7ebd0256df50c7df7da7dda0a1f52976a874b8'
SEMANTIC = 'a07e0b7c64b9d7fb98adebf3e11853a6b9127734c63d546ae4e714ef28213bd2'
BTN = 'aec6b0f908f6dcb31c9748b5655993a2760e9b8c3b4a585ed507d8f5bee75c65'
BTN_AUDIT = 'f635a763b08335eec1ea78376456399b1c8d102c9220c1bfd7a4553da4d203cb'
ARO2 = 'fef359cdeabead03b6e80a886fe1152304dbc9c244434a15773d532bd88e0008'
QUASAR = '02cc6ab17a8522bc34113c340c7b976ee67f7fb53eed2368227928cbb39f1a5b'
QUASAR_AUDIT = 'aafb8e0ecc62712cccfd82d127cc359d42e3f045ff13a23c5337f7bf038912b1'
MOONSHOT = '149dc665617d54f39f787f289489288ce22a4b37cf38b01851fa66bd13060b03'
GOEDEL = ('Goedel-LM/Goedel-Prover-V2-32B', '851bf85d329b0f819e1a44db30e05d16e07d15c0')
GPU_CASCADE_REASONS = ('tier_32b_capacity_503', 'tier_32b_unverified_preflight')
ARO_SCRIPT = '551eb07e61ba6f7acf5a6db29d3b4f397e4554ac952aaa8f961a35609e59487c'
PANDOC = '3dd273647f0265cb439f22976d5366a54b071a3783f6fec50838b47fb53d701b'
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
TACTICS = ('rfl', 'simp', 'linarith', 'nlinarith', 'omega', 'decide')
LEAN_EXIT = re.compile(r'#\s*exit\b')
PC = {'anthropic': 'claude-opus-5-5-high', 'deepseek': 'deepseek-v4.1-flash'}
BTN_RUN = '2026-12-btn-std1-conic-aarc'
QUASAR_RUN = '2026-12-wave3a-quasar-gd'
ARCHIVES = {
    BTN_RUN: (5, BTN), QUASAR_RUN: (6, QUASAR),
    '2026-12-bsu-t1-noisy-adr': (5, '58de060bf554fdc2057c78b815ee36aff55577cbd1d81beb44794417e7fcb192'),
    '2026-12-bsu-t2-noisy-regret': (6, '452b0614e215627ce87361680b1efccc80e98d8dd1083177505ac6cf330f5858'),
    '2026-12-moonshot-tuza-1981': (3, 'e6e6fbf2a28be3ac8d194e4144f634ddc9cde52ee999e7ef546fd42ba2bef1d4'),
}
PROOFS = {'case2a': BTN, 'case2b': ARO2, 'case3': QUASAR, 'case4': MOONSHOT}
GATES = 'identity case1 case2a case2b case3 case4 universal'


def module(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / 'scripts' / (name + '.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# Reuse the production wire readers, not the previous releases' pass criteria.
w1, w2 = module('ar-w1-eval'), module('ar-w2-eval')
require, closed, same, pick = w2.require, w2.closed, w2.same, w2.pick
read, decode, canonical, digest, sha = w2.read, w2.decode, w2.canonical, w2.digest, w2.sha
integer, rows, hex_hash, stamp = w2.integer, w2.rows, w2.hex_hash, w2.stamp
lean = runpy.run_path(str(ROOT / w1.TRANSLATOR))
# The same Lean lexer and outer-header parser used by the controller's
# isolated helper scanner. Resolve its sibling import from the checkout only.
sys.path.insert(0, str(ROOT / 'engine/v6'))
try:
    lsp = module('ar-lean-lsp-bwrap')
    sandbox = sys.modules['sandbox']
    require(Path(sandbox.__file__).resolve() == ROOT / 'engine/v6/sandbox.py')
finally:
    sys.path.pop(0)


def text(value):
    require(type(value) is str and value.strip())
    return value


def fixture(name, expected):
    data = read(FIXTURES / name)
    require(digest(data) == expected, 'frozen fixture drift')
    return data


def public_key(value):
    key = base64.b64decode(value, validate=True)
    require(len(key) == 32 and any(key) and base64.b64encode(key).decode() == value)
    return key


def trust(policy):
    same(policy['schema_version'], 3)
    pubs = policy['redteam_pubs']
    closed(pubs, w2.FAMILIES)
    keys = [public_key(x) for x in (policy['sweep_pub'], policy['owner_pub'], *pubs.values())]
    require(len(set(keys)) == len(keys), 'non-independent trust roots')
    for family, model in PC.items():
        same(policy['model_family_map'][model], family)
    return keys[0]


def verify_v3(pub, domain, payload, signature=None):
    # V3 paper domains are distinct from the Wave 2 v4 proof domains.
    message = payload.copy()
    if signature is None:
        signature = message.pop('signature')
    sig = base64.b64decode(signature, validate=True)
    require(len(sig) == 64 and base64.b64encode(sig).decode() == signature)
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        (directory / 'key').write_bytes(bytes.fromhex('302a300506032b6570032100') + pub)
        (directory / 'sig').write_bytes(sig)
        (directory / 'msg').write_bytes(f'autoresearcher/v3/{domain}/v1\0'.encode() + canonical(message))
        subprocess.run(['/usr/bin/openssl', 'pkeyutl', '-verify', '-pubin', '-rawin', '-keyform', 'DER',
                        '-inkey', 'key', '-sigfile', 'sig', '-in', 'msg'], cwd=directory, check=True,
                       capture_output=True, timeout=10, env={'PATH': '/usr/bin:/bin'})


def file_inventory(entries):
    files = {}
    for f in rows(entries):
        closed(f, 'path sha256 loc')
        require(re.fullmatch(r'Solution/(?:Vault/)?[A-Za-z0-9_]+\.lean', f['path']) and f['path'] not in files)
        hex_hash(f['sha256'])
        integer(f['loc'], 1)
        files[f['path']] = f['sha256']
    return files


def audit(a, challenge, helper=False):
    """Validate the actual ar-v6 receipt; its success field is status=verified."""
    closed(a, 'schema_version status failure_code challenge_path challenge_sha256 solution_files lean_version '
           'target_decl resolved_proof_decl resolved_goal_decl axioms sorry_count comparator_pass leanchecker_pass '
           'sandbox_enforced sandbox_backend elapsed_ms timestamp_utc', 'challenge_decl expected_type_sha256')
    require(a['schema_version'] == ('ar-v6.helper-audit.v1' if helper else 'ar-v6.audit.v1') and
            a['challenge_sha256'] == challenge and a['status'] == 'verified' and a['failure_code'] == '' and
            a['sandbox_backend'] == 'bwrap-unshare-net' and all(a[k] is True for k in
            ('comparator_pass', 'leanchecker_pass', 'sandbox_enforced')), 'failed kernel audit')
    path = Path(a['challenge_path'])
    require(not path.is_absolute() and path.name == 'Challenge.lean' and '..' not in path.parts and
            not set('\\%\x00') & set(str(path)) and re.search(r'\b4\.35\.', a['lean_version']))
    integer(a['sorry_count'], 0, 0)
    integer(a['elapsed_ms'])
    stamp(a['timestamp_utc'])
    axioms = rows(a['axioms'], 0)
    require(len(set(axioms)) == len(axioms) and set(axioms) <= AXIOMS)
    if helper:
        require(a['resolved_goal_decl'] == 'V6Expected' and a['target_decl'] == a['resolved_proof_decl'])
        if 'expected_type_sha256' in a:
            hex_hash(a['expected_type_sha256'])
    else:
        target, resolved = text(a['target_decl']), text(a['resolved_proof_decl'])
        require('expected_type_sha256' not in a and (resolved == target or resolved.endswith('.' + target)) and
                a['resolved_goal_decl'] in (text(a['challenge_decl']), 'Challenge.' + a['challenge_decl']))
    return file_inventory(a['solution_files'])


SCREEN = ('schema_version node_id node_revision lean_statement_sha256 branch_id verdict solver_backend '
          'sandbox_enforced ir_sha256 witness witness_replayed evaluated_feasible_points elapsed_ms timestamp_utc')
VERDICTS = {'falsified', 'survived', 'inconclusive_unsupported', 'inconclusive_empty_domain',
            'inconclusive_timeout', 'inconclusive_unknown', 'inconclusive_unreplayed'}


def screen(item, data, candidate):
    closed(data, 'screen warnings wall_ms stderr', 'kernel_replay_receipt' if candidate else '')
    integer(data['wall_ms'])
    require(data['stderr'] in ('', 'REDACTED'))
    spec, s = w1.request(item), data['screen']
    closed(s, SCREEN, 'kernel_replay_sha256' if candidate else '')
    w1.check_ref(s, spec)
    stamp(s['timestamp_utc'])
    integer(s['elapsed_ms'])
    integer(s['evaluated_feasible_points'])
    verdict = s['verdict']
    require(s['schema_version'] == ('ar.sublemma_screen.v2' if candidate else 'ar.sublemma_screen.v1') and
            s['branch_id'] == 'fast_pass' and verdict in VERDICTS and type(s['sandbox_enforced']) is bool and
            s['solver_backend'] in ('', 'numeric', 'z3', 'sympy', 'plausible', 'finite_grid'))
    if verdict in ('falsified', 'survived'):
        require(s['sandbox_enforced'] and s['solver_backend'])
        if verdict == 'survived' or not candidate:
            require(s['solver_backend'] in ('finite_grid', 'z3', 'sympy'))
        if s['solver_backend'] == 'finite_grid':
            integer(s['evaluated_feasible_points'], 1)
        hex_hash(s['ir_sha256'])
    warnings = rows(data['warnings'], 0)
    if verdict != 'falsified':
        require(s['witness'] == {} and s['witness_replayed'] is False and
                'kernel_replay_sha256' not in s and 'kernel_replay_receipt' not in data)
    else:
        require(type(s['witness']) is dict and s['witness_replayed'] is True and not warnings)
    if not candidate:
        require(not warnings)
        return verdict
    if verdict == 'inconclusive_unsupported':
        require(not warnings and not s['solver_backend'] and s['ir_sha256'] == '')
    else:
        require(item['group'] != 'U' and s['ir_sha256'] == lean['canonical_hash'](
            lean['translate_lean_statement'](item['lean_statement'])))
    if verdict == 'falsified':
        require(item.get('hard_prunable') is True and item['group'] == 'F', 'false HARD_PRUNE')
        r = data['kernel_replay_receipt']
        closed(r, 'schema_version node_id node_revision lean_statement_sha256 lean_statement challenge_source '
               'expected_type_source solution_source expected_type_sha256 source_sha256 witness verifier_receipt')
        w1.verify_receipt(r, s, spec, lean)
        verifier = r['verifier_receipt']
        files = audit(verifier, digest(r['challenge_source'].encode()), helper=True)
        slug = 'ar_refute_' + spec['lean_statement_sha256'][:8]
        same(files, {'Solution/Vault/' + slug + '.lean': r['source_sha256']})
        same(verifier['solution_files'][0]['loc'], physical_loc(r['solution_source'].encode()))
        header = r['expected_type_source'].split('def V6Expected : Prop := ')[0]
        theorem = f"theorem {verifier['target_decl']} : ¬ ({item['lean_statement']}) := by\n"
        require(r['solution_source'].startswith(header + theorem), 'wrong replay theorem')
        sandbox.assert_static_safe(r['solution_source'], label='refutation', allow_sorry=False)
        require(not LEAN_EXIT.search(sandbox.strip_lean_comments_and_strings(r['solution_source'], preserve_offsets=True)),
                'early Lean termination')
    if warnings:
        require(len(warnings) == 1 and 'defect_class' in item and s['sandbox_enforced'])
        w = warnings[0]
        closed(w, 'schema_version node_id node_revision lean_statement_sha256 branch_id warning_id defect_class '
               'evidence_kind solver_backend ir_sha256 normalized_margin normalized_hypothesis_residual point_scale '
               'detail timestamp_utc', 'candidate_point')
        w1.check_ref(w, spec)
        stamp(w['timestamp_utc'])
        same(pick(w, 'branch_id solver_backend ir_sha256'), pick(s, 'branch_id solver_backend ir_sha256'))
        ref = f"fast_pass:{item['id']}:1:{s['lean_statement_sha256']}:{item['defect_class']}"
        require(w['schema_version'] == 'ar.falsify_warning.v1' and w['warning_id'] == 'warn-' + digest(ref.encode()) and
                w['defect_class'] == item['defect_class'] and w['evidence_kind'] == item['evidence_kind'])
        m, r, scale = (w[k] for k in ('normalized_margin', 'normalized_hypothesis_residual', 'point_scale'))
        require(all(type(n) in (float, int) and math.isfinite(n) for n in (m, r, scale)) and scale >= 1)
        require(type(w['detail']) is str and all(type(v) is str for v in w.get('candidate_point', {}).values()))
        if item['id'] == 'D1':
            require(verdict == 'inconclusive_empty_domain' and s['solver_backend'] == 'z3' and m == r == 0 and scale == 1)
        else:
            require(verdict == 'inconclusive_unreplayed' and s['solver_backend'] == 'numeric' and m > 1e-3 and 0 <= r < 1e-9)
    return verdict


def semantic(results):
    queries = decode(fixture('w1_semantic_queries_20.json', SEMANTIC))['queries']
    closed(results, 'hybrid dense')
    metrics = {}
    for mode, minimum in (('hybrid', 16), ('dense', 14)):
        ranking = results[mode]
        closed(ranking, {f'Q{i:02}' for i in range(1, 21)})
        recalls = []
        for q in queries:
            result = ranking[q['id']]
            closed(result, set(q) | {'hybrid', 'top10', 'found', 'recall'})
            hits = w1.ranked(canonical(result['top10']), mode == 'hybrid')
            names = {hit['name'] for hit in hits}
            require(len(names) == 10, 'duplicate semantic hit')
            relevant = set(q['relevant_decls'])
            found = sorted(names & relevant)
            recall = len(found) / min(10, len(relevant))
            same(result, dict(q, hybrid=mode == 'hybrid', top10=hits, found=found, recall=recall))
            recalls.append(recall)
        count = sum(x > 0 for x in recalls)
        require(count >= minimum, 'Hit@10 below locked floor')
        metrics[mode] = {'hits': count, 'Hit@10': count / 20, 'macro_recall@10': sum(recalls) / 20}
    return metrics


def case1(g, revision):
    closed(g, 'tree_sha256 fixtures_sha256 baseline candidate screens restart_parity semantic semantic_receipt_sha256')
    hex_hash(g['tree_sha256'])
    hex_hash(g['semantic_receipt_sha256'])
    same(g['fixtures_sha256'], {'w1_falsifier_20.json': FALSIFIER, 'w1_semantic_queries_20.json': SEMANTIC})
    for side, commit in (('baseline', BASELINE), ('candidate', revision)):
        build = g[side]
        closed(build, 'commit binary_sha256 source_sha256')
        same(build['commit'], commit)
        hex_hash(build['binary_sha256'])
        sources = [w1.TRANSLATOR, w1.SOLVER]
        if side == 'candidate':
            sources.extend(['scripts/ar-falsify-num.py', 'engine/v6/semantic_mathlib.py'])
            same(build['source_sha256'], {name: digest(read(ROOT / name)) for name in sources})
        else:
            same(build['source_sha256'], {
                w1.TRANSLATOR: 'b08a089961e25ba2894721488f4d4d64605852e533a612db49e9daa6ed602ad3',
                w1.SOLVER: '1f4b14c7485d069e7ff956b7fe9a8b7692ab1842cf79b3e4d6501619990d7c56',
            })
    require(g['baseline']['binary_sha256'] != g['candidate']['binary_sha256'] and revision != BASELINE)
    items = decode(fixture('w1_falsifier_20.json', FALSIFIER))['items']
    ids = {f'{group}{i}' for group, size in zip('TFDU', (6, 5, 5, 4)) for i in range(1, size + 1)}
    closed(g['screens'], ids)
    hard, soft, unsupported, true = [], [], 0, 0
    for item in items:
        key = item['id']
        pair = g['screens'][key]
        closed(pair, 'baseline candidate')
        screen(item, pair['baseline'], False)
        verdict = screen(item, pair['candidate'], True)
        if verdict == 'falsified':
            hard.append(key)
        if pair['candidate']['warnings']:
            soft.append(key)
        unsupported += verdict == 'inconclusive_unsupported'
        true += item['group'] == 'T' and verdict != 'inconclusive_unsupported'
    require(unsupported <= 5 and len(hard) >= 2 and soft and true >= 5, 'falsifier threshold')
    parity = g['restart_parity']
    closed(parity, 'nodes_control nodes_with_warning pruned_control pruned_with_warning evidence')
    ev = parity['evidence']
    closed(ev, 'Test Action Elapsed')
    require(ev['Test'] == 'TestV4WarningRestartParity' and ev['Action'] == 'pass' and
            type(ev['Elapsed']) in (float, int) and 0 <= ev['Elapsed'] < math.inf)
    nodes = parity['nodes_control']
    require(type(nodes) is dict and len(nodes) >= 3 and all(text(k) and v == 'active' for k, v in nodes.items()))
    same(parity['nodes_with_warning'], nodes)
    for k in ('pruned_control', 'pruned_with_warning'):
        integer(parity[k], 0, 0)
    return {'baseline_version': '0.4.0', 'candidate_version': VERSION, 'reference': CLAY,
            'HARD_PRUNE': hard, 'SOFT_WARNING': soft, 'false_hard_prunes': 0, 'true_lemmas': true,
            'inconclusive_unsupported': unsupported, 'unsupported_rate': unsupported / 20, 'semantic': semantic(g['semantic'])}


PROVENANCE = w2.PROVENANCE.split(' open_prover_models')[0]
MODEL_FIELDS = 'model_id model_revision_sha gpu effective_dtype calls verified_leaves cumulative_cu_milli cumulative_cu verified_leaf_bindings'
CORE = 'run_id proof_envelope_sha256 proof_envelope audit_receipt pipeline_check mode'


def attributions(models):
    """ProofProvenance model tuples and leaf credits, including imported ones without local egress."""
    identities = []
    used = {key: set() for key in ('call_id', 'egress_event_sha256', 'local_audit_receipt_sha256')}
    for model in rows(models):
        closed(model, MODEL_FIELDS)
        unstarted = model['effective_dtype'] == 'uninitialized'
        identities.append(colab_model(model, 'model_id', unstarted))
        bindings = rows(model['verified_leaf_bindings'], 0)
        same(model['verified_leaves'], len(bindings))
        calls = integer(model['calls'], len(bindings))
        require(not unstarted or calls == 0)
        milli = integer(model['cumulative_cu_milli'], int(calls == 0))
        require(type(model['cumulative_cu']) in (int, float) and model['cumulative_cu'] == milli / 1000)
        for binding in bindings:
            closed(binding, w2.BINDING)
            require(binding['model_repo'] == model['model_id'] and binding['model_revision_sha'] == model['model_revision_sha'])
            require(re.fullmatch('[a-z0-9]{8,32}', binding['call_id']) and re.fullmatch('b(?:0[1-9]|[1-9][0-9])', binding['branch_id'])
                    and text(binding['node_id']) and text(binding['leaf_decl']))
            integer(binding['node_revision'], 1)
            integer(binding['round'], 0, 3)
            path = text(binding['assembled_file'])
            require(path.startswith('Solution/') and path.endswith('.lean') and not set('\\\x00') & set(path)
                    and all(part and not part.startswith('.') for part in path.split('/')))
            for key, value in binding.items():
                if key.endswith('_sha256'):
                    hex_hash(value)
            for key, seen in used.items():
                require(binding[key] not in seen, 'duplicate leaf credit')
                seen.add(binding[key])
    require(sorted(set(identities)) == identities, 'duplicate or unsorted attribution')


def signed_provenance(env, pub, run_id, pin, status):
    closed(env, 'provenance signature')
    p = env['provenance']
    require(type(p) is dict)
    mode = p.get('stage_4_mode')
    require(mode in ('fast_pass', 'blueprint_portfolio', 'imported_verified'))
    if mode == 'blueprint_portfolio':
        closed(p, PROVENANCE, 'open_prover_models critic_reviews_sha256 colab_egress_sha256')
    else:
        closed(p, PROVENANCE, 'inherited_open_prover_models' if mode == 'imported_verified' else '')
    require(p['schema_version'] == 'ar.proof_provenance.v2' and text(p['engine_version']) and
            p['run_id'] == run_id and p['authoritative'] is True and p['status'] == status and
            p['barrier_report_sha256'] == '' and sha(env) == pin, 'stale or mixed generation')
    integer(p['ledger_head_seq'], 1)
    empty = {'barrier_report_sha256', 'citations_trace_sha256'}
    if status == 'interrupted':
        require(p['stage_4_mode'] == 'blueprint_portfolio' and p['audit_receipt_sha256'] == p['simplify_receipt_sha256'] == '')
        empty.update(('audit_receipt_sha256', 'simplify_receipt_sha256'))
    for key, value in p.items():
        if key.endswith('_sha256') and not (key in empty and value == ''):
            hex_hash(value)
    w2.verify_signature(pub, 'proof-meta', p, env['signature'])
    families = rows(p['contributing_families'])
    require(len(families) == len(set(families)) and p['prover_family'] in families and
            p['strategist_family'] in ('', *families) and
            (families == [p['prover_family']] and p['prover_family'] in ('openai', 'google', 'deepseek') or
             sorted(families) == ['google', 'openai']))
    require((p.get('colab_egress_sha256', '') != '') == bool(p.get('open_prover_models')), 'unpaired open prover attribution')
    for field in ('open_prover_models', 'inherited_open_prover_models'):
        if field in p:
            attributions(p[field])
    return p


def provenance(g, pub, status):
    p = signed_provenance(g['proof_envelope'], pub, g['run_id'], g['proof_envelope_sha256'], status)
    require(p['engine_version'] == VERSION and g['mode'] in ('STANDARD', 'BOUNDED_MOONSHOT'), 'stale or mixed generation')
    families = p['contributing_families']
    if p['stage_4_mode'] == 'imported_verified':
        same(p['strategist_family'], '')
    elif g['mode'] == 'BOUNDED_MOONSHOT':
        require(p['stage_4_mode'] == 'blueprint_portfolio' and p['prover_family'] == 'openai' and
                p['strategist_family'] == 'google' and sorted(families) == ['google', 'openai'])
    else:
        require(families == [p['prover_family']] and p['strategist_family'] in ('', p['prover_family']))
    # Only interrupted live allocations can be billed before their first inference.
    for model in p.get('open_prover_models', []):
        require(model['cumulative_cu_milli'] > 0 and (status == 'interrupted' or model['calls'] > 0))
    return p


def colab_model(record, field='model_repo', unstarted=False):
    dtype = 'bfloat16' if record['gpu'] == 'A100' else 'fp8_per_tensor'
    key = w2.model_tuple(dict(record, effective_dtype=dtype), field)
    same(record['effective_dtype'], 'uninitialized' if unstarted else dtype)
    return (*key[:3], record['effective_dtype'])


def parent(g, challenge, pub):
    p = provenance(g, pub, 'proved')
    same(p['challenge_sha256'], challenge)
    # The producer publishes auditName via RunMutation.livePath in 05_verify.
    # Keep the required passed projection outside the signed ar-v6 bytes.
    receipt = g['audit_receipt']
    closed(receipt, 'passed receipt')
    a = receipt['receipt']
    require(receipt['passed'] is True and sha(a) == p['audit_receipt_sha256'], 'unbound winning audit')
    files = audit(a, challenge)
    if challenge in (ARO2, MOONSHOT):
        name = 'btn_aro2_ellipsoidal_aarc_duality' if challenge == ARO2 else 'aro_multistage_causal_transfer_hierarchy'
        same(a['resolved_goal_decl'], 'Challenge.' + name)
        same(p['stage_4_mode'], 'blueprint_portfolio')
    same(g['pipeline_check'], {'command': 'pipeline-check --through-stage 5', 'run_id': p['run_id'],
                               'proof_envelope_sha256': g['proof_envelope_sha256'], 'report': report(5)})
    return p, files


def critic(g, p, pub, policy):
    committed = [e for e in g['run_ledger'] if e['event'] == 'critic_reviewed']
    entries = {e['artifact_sha256']: e for e in committed}
    require(len(entries) == len(committed), 'duplicate critic commitment')
    reviews, manifest = {}, {}
    for name, r in g['critic_reviews'].items():
        closed(r, 'schema_version run_id wave_epoch lineage_id branch_id revision blueprint_sha256 critic_family '
               'critic_model controller_tab_id verdict findings timestamp_utc signature')
        epoch, rev = integer(r['wave_epoch'], 1), integer(r['revision'], 0, 1)
        stamp(r['timestamp_utc'])
        hex_hash(r['blueprint_sha256'])
        require(r['schema_version'] == 'ar.critic_review.v1' and r['run_id'] == p['run_id'] and
                re.fullmatch(r'l(?:0[1-9]|[1-9]\d)', r['lineage_id']) and re.fullmatch(r'b(?:0[1-9]|[1-9]\d)', r['branch_id']) and
                name == f"{epoch}_{r['lineage_id']}_r{rev}.json" and
                policy['model_family_map'][r['critic_model']] == r['critic_family'] == p['prover_family'])
        require(rev == 0 or name.replace('_r1.', '_r0.') in g['critic_reviews'])
        require(r['verdict'] in ('PASS', 'REVISE_SKETCH', 'CONDITION_DEFECT', 'INCONCLUSIVE_FALLBACK'))
        findings = rows(r['findings'], int(r['verdict'] in ('REVISE_SKETCH', 'CONDITION_DEFECT')))
        require(len(findings) <= 16 and (not findings or r['verdict'] != 'INCONCLUSIVE_FALLBACK'))
        for f in findings:
            closed(f, 'category severity node_id detail')
            require(f['category'] in ('logic_gap', 'condition_defect', 'missing_assumption', 'circular_reasoning',
                                      'dependency_gap', 'lean_feasibility') and f['severity'] in ('minor', 'major', 'critical')
                    and len(f['node_id'].encode()) <= 128 and len(text(f['detail']).encode()) <= 2048)
        w2.verify_signature(pub, 'critic-review', r)
        h = sha(r)
        e = entries.pop(h)
        commitment = pick(r, 'lineage_id branch_id revision blueprint_sha256 verdict')
        require(e['controller_tab_id'] == r['controller_tab_id'] and e['epoch'] == epoch and
                e['family'] == r['critic_family'] and e['role'] == canonical(commitment).decode())
        manifest['04_proof/critic_reviews/' + name] = h
        reviews[h] = r, e
    require(not entries and manifest and sha(manifest) == p['critic_reviews_sha256'], 'critic inventory mismatch')
    # The controller commits the candidate before inserting critic_review_sha256.
    branch = g['committed_branch']
    closed(branch, 'branch_id lineage_id critic_review_sha256 strategy_summary nodes')
    review, commitment = reviews[branch['critic_review_sha256']]
    epoch = max(e['epoch'] for e in g['run_ledger'] if e['event'] == 'epoch_reserved')
    require(review['wave_epoch'] == epoch and review['branch_id'] == branch['branch_id'] and
            review['lineage_id'] == branch['lineage_id'] and review['verdict'] != 'INCONCLUSIVE_FALLBACK' and
            (review['revision'] == 1 or review['verdict'] == 'PASS') and
            review['blueprint_sha256'] == sha(pick(branch, 'branch_id lineage_id strategy_summary nodes')), 'unbound blueprint')
    # The signed review must precede a real formalizer turn, not merely
    # appear somewhere in the same epoch as an already completed attempt.
    turns = {e['controller_tab_id'] for e in g['run_ledger'] if e['event'] == 'worker_launched' and
             e['role'] == 'formalizer' and e['family'] == p['prover_family'] and e['epoch'] == epoch and
             e['seq'] > commitment['seq']}
    retired = [e for e in g['run_ledger'] if e['event'] == 'worker_retired' and e['controller_tab_id'] in turns]
    require(retired, 'no post-review formalizer turn')
    seen = set()
    for n in rows(branch['nodes']):
        closed(n, 'node_id node_revision parent_node_id depth deps critical lean_statement tactic_family falsify_spec')
        require(text(n['node_id']) not in seen and type(n['critical']) is bool and text(n['tactic_family']))
        deps = rows(n['deps'], 0)
        require(len(set(deps)) == len(deps) and all(text(dep) for dep in deps))
        seen.add(n['node_id'])
        integer(n['depth'], 1, 3)
        integer(n['node_revision'], 1)
        spec = n['falsify_spec']
        closed(spec, 'schema_version node_id node_revision lean_statement_sha256 lean_statement kind variables assumptions conclusion smt2_conclusion')
        same(pick(spec, 'node_id node_revision lean_statement'), pick(n, 'node_id node_revision lean_statement'))
        require(spec['schema_version'] == 'ar.sublemma_check.v1' and
                spec['lean_statement_sha256'] == digest(text(n['lean_statement']).encode()))
        for variable in rows(spec['variables'], 0):
            closed(variable, 'name sort grid')
    dag = TopologicalSorter({n['node_id']: n['deps'] for n in branch['nodes']})
    require(set(dag.static_order()) == seen, 'unknown blueprint prerequisite')
    return branch['branch_id'], epoch, retired[0]


def verified_declarations(graph, p, files, target):
    """Only verified prerequisites reachable from the unique winning target count."""
    closed(graph, 'schema_version graph_version checkpoint_event phase max_concurrent_lean_procs nodes')
    require(graph['schema_version'] == 'ar.proof_graph.v1' and graph['phase'] == 'verified' and
            sha(graph) == p['proof_graph_sha256'], 'unbound winning proof graph')
    integer(graph['graph_version'], 1)
    integer(graph['max_concurrent_lean_procs'], 0, 3)
    nodes, materialized, roots = {}, set(), []
    for n in rows(graph['nodes']):
        closed(n, 'id name kind file start end deps node_revision lean_statement_sha256 blueprint_id lean_decl_id '
               'parent_node_id depth status branch_id critical live_source_path source_sha256 sorry_count '
               'obstruction_ids vault_ref updated_utc')
        require(text(n['id']) not in nodes and type(n['critical']) is bool)
        nodes[n['id']] = n
        integer(n['node_revision'], 1)
        integer(n['depth'], 0, 3)
        hex_hash(n['lean_statement_sha256'])
        stamp(n['updated_utc'])
        for field in ('deps', 'obstruction_ids'):
            values = rows(n[field], 0)
            require(len(set(values)) == len(values) and all(text(value) for value in values))
        if not n['file']:
            require(n['file'] == n['source_sha256'] == n['live_source_path'] == '' and n['status'] not in ('verified', 'proved'))
            integer(n['start'], 0, 0)
            integer(n['end'], 0, 0)
            continue
        name, path = text(n['name']), n['file']
        require(n['status'] == 'verified' and n['lean_decl_id'] == name and n['live_source_path'] == '04_proof/' + path
                and files[path] == n['source_sha256'] and (path, name) not in materialized)
        materialized.add((path, name))
        integer(n['sorry_count'], 0, 0)
        integer(n['end'], integer(n['start'], 1))
        if name == target and n['kind'] in ('lemma', 'theorem'):
            roots.append(n['id'])
    require(len(roots) == 1, 'missing or ambiguous verified parent declaration')
    # TopologicalSorter rejects cycles but implicitly adds unknown prerequisites.
    order = tuple(TopologicalSorter({key: n['deps'] for key, n in nodes.items()}).static_order())
    require(len(order) == len(nodes), 'unknown proof dependency')
    reachable = set(roots)
    for key in reversed(order):
        if key in reachable:
            require(nodes[key]['file'], 'historical node in verified proof')
            reachable.update(nodes[key]['deps'])
    return {(nodes[key]['file'], nodes[key]['name']) for key in reachable if nodes[key]['kind'] in ('lemma', 'theorem')}


def egress(g, p, paid, reviewed, files):
    """Reconstruct every model from intents and settled sessions, not model counts."""
    events, audits = rows(g['colab_egress']), g['leaf_audits'].copy()
    target = g['audit_receipt']['receipt']['resolved_proof_decl']
    declarations = verified_declarations(g['proof_graph'], p, files, target)
    require(type(audits) is dict and digest(b''.join(canonical(r) + b'\n' for r in events)) == p['colab_egress_sha256'])
    sessions, settled, calls, commitments, models = {}, set(), {}, [], {}
    intervals, winners = {}, []
    billed = {e['artifact_sha256']: e for e in g['run_ledger'] if e['event'] in ('open_prover_attempt', 'colab_session_settled')}
    for r in events:
        phase, name, epoch = r['phase'], r['session_name'], integer(r['epoch'], 1)
        require(r['schema_version'] == 'ar.colab_egress.v1' and r['run_id'] == p['run_id'] and
                r['allow_colab_prover'] is True and r['authorization_source'] in ('cli_flag', 'intake_opt_in') and
                name not in settled and re.fullmatch('ar-leaf-[a-z0-9]{8}-[a-z0-9]{8}', name))
        key = colab_model(r)
        cascade = r.get('gpu_cascade_reason')
        if 'gpu_cascade_reason' in r:
            require(key == w2.L4 and cascade in GPU_CASCADE_REASONS)
        if name not in sessions:
            require(phase == 'intent' and name == 'ar-leaf-' + digest(p['run_id'].encode())[:8] + '-' + r['call_id'][:8])
        session = epoch, key, r['authorization_source'], cascade
        require(sessions.setdefault(name, session) == session, 'session identity drift')
        model = models.setdefault(key, {'calls': 0, 'mcu': 0, 'bindings': []})
        when = stamp(r['timestamp_utc'])
        for k in ('round elapsed_ms elapsed_sec start_balance_mcu stop_balance_mcu ' + w2.COUNTS).split():
            if k in r:
                integer(r[k], 1)
        if phase != 'intent':
            # EventDigest omits the key entirely, rather than hashing an empty self-reference.
            require(w2.event_digest(r) == r['egress_event_sha256'], 'wrong EventDigest')
            event = 'colab_session_settled' if phase == 'session_settled' else 'open_prover_attempt'
            commitments.append((event, r['egress_event_sha256'], name, epoch))
            same(billed[r['egress_event_sha256']]['timestamp_utc'], r['timestamp_utc'])
        if phase == 'session_settled':
            model['mcu'] += w2.settlement(r)
            first, last = intervals[name]
            require(stamp(r['session_started_utc']) <= first <= last <= stamp(r['session_stopped_utc']),
                    'inference outside paid session')
            settled.add(name)
            continue
        first, last = intervals.get(name, (when, when))
        require(last <= when, 'out-of-order inference')
        intervals[name] = first, when
        require(phase in ('intent', 'complete') and r['sanitized_ok'] is True and r['worker_script_sha256'] == w2.WORKER_SHA)
        hex_hash(r['goal_sha256'])
        hex_hash(r['prompt_sha256'])
        call, rnd = r['call_id'], integer(r.get('round', 0), 0, 3)
        require(re.fullmatch('[a-z0-9]{8,32}', call) and re.fullmatch(r'b(?:0[1-9]|[1-9]\d)', r['branch_id'])
                and text(r['node_id']) and text(r['leaf_decl']) and integer(r['node_revision'], 1))
        prev = calls.get(call)
        calls[call] = r
        if prev:
            same(pick(prev, w2.LEAF + ' session_name'), pick(r, w2.LEAF + ' session_name'))
            require(stamp(prev['timestamp_utc']) <= stamp(r['timestamp_utc']))
        fields = w2.COMMON + ' ' + w2.INFERENCE
        if phase == 'intent':
            closed(r, fields, 'round gpu_cascade_reason')
            require((not prev and rnd == 0) or (prev and prev['phase'] == 'complete' and
                    not prev.get('candidates_verified') and rnd == prev.get('round', 0) + 1), 'duplicate call')
            model['calls'] += 1
            continue
        closed(r, fields + ' egress_event_sha256',
               'round gpu_cascade_reason elapsed_ms selected_candidate_index local_audit_receipt_sha256 ' + w2.COUNTS)
        require(prev and prev['phase'] == 'intent' and rnd == prev.get('round', 0) and prev['prompt_sha256'] == r['prompt_sha256'])
        count, compiled = r.get('candidates_returned', 0), r.get('candidates_attempted_compile', 0)
        require(compiled + r.get('candidates_statically_rejected', 0) <= count)
        if 'candidates_verified' not in r:
            require('selected_candidate_index' not in r and 'local_audit_receipt_sha256' not in r)
            continue
        require(r['candidates_verified'] == 1 and compiled > 0)
        integer(r['selected_candidate_index'], 0, count - 1)
        local = audits[r['local_audit_receipt_sha256'] + '.json']
        binding = w2.verified_leaf(r, audits)
        require(stamp(prev['timestamp_utc']) <= stamp(local['verified_utc']), 'audit predates intent')
        model['bindings'].append(binding)
        path, decl = binding['assembled_file'], binding['leaf_decl']
        if (key[:2] == GOEDEL and (r['branch_id'], epoch) == reviewed[:2] and
                files.get(path) == binding['assembled_file_sha256'] and (path, decl) in declarations):
            turn = reviewed[2]
            require(turn['seq'] < billed[r['egress_event_sha256']]['seq'] and
                    stamp(turn['timestamp_utc']) <= stamp(prev['timestamp_utc']), 'attempt predates formalizer')
            # VerifyBranchLeaf counts remaining holes in this exact file. The
            # audited final file cannot be the result of a partial splice.
            integer(local['sorry_after'], 0, 0)
            # Mirror worker.nextLeaf: screened helpers use branch-qualified
            # identities, while the parent itself can use the target node.
            ref = binding['node_id']
            planned = {f"{reviewed[0]}:{n['node_id']}": n for n in g['committed_branch']['nodes']}
            if ref in planned:
                node = planned[ref]
                require(decl == 'Solution.Vault.' + node['node_id'] + '.fact' and
                        binding['node_revision'] >= node['node_revision'], 'stale planned leaf')
            else:
                require((ref == 'target' and decl == target) or ref == reviewed[0] + ':' + path + '#' + decl,
                        'unbound leaf identity')
            winners.append(binding['call_id'])
    require(not audits and settled == sessions.keys() and all(r['phase'] == 'complete' for r in calls.values()))
    require(paid == commitments and len({c[1] for c in commitments}) == len(paid), 'ledger / egress artifact mismatch')
    require([w2.model_tuple(m, 'model_id') for m in rows(p['open_prover_models'])] == sorted(models))
    for m in p['open_prover_models']:
        model = models[w2.model_tuple(m, 'model_id')]
        same(m['calls'], model['calls'])
        same(m['cumulative_cu_milli'], model['mcu'])
        require(type(m['cumulative_cu']) in (float, int) and m['cumulative_cu'] == model['mcu'] / 1000)
        same(m['verified_leaves'], len(model['bindings']))
        same(m['verified_leaf_bindings'], sorted(model['bindings'], key=lambda b: b['egress_event_sha256']))
    cap = 30_000 if g['mode'] == 'STANDARD' else 80_000
    require(sum(m['mcu'] for m in models.values()) <= cap, 'run CU cap exceeded')
    require(winners, 'no pinned 32B leaf in winning parent audit')
    return winners


def semantic_use(g, index_sha, pub):
    """Join the observed Case 2(b) query to the actual signed Wave 1 index."""
    envelope = g['semantic_index']
    closed(envelope, 'schema_version receipt signature')
    require(envelope['schema_version'] == 'ar.semantic_index_envelope.v1' and sha(envelope) == index_sha)
    receipt = envelope['receipt']
    closed(receipt, 'manifest_sha256 mathlib_rev prelude_sha256 declarations_sha256 embed_model_id embed_model_rev '
           'embed_model_sha256 dims quantization row_count vectors_sha256 sqlite_sha256 loogle_sqlite_sha256')
    for key, value in receipt.items():
        if key.endswith('_sha256'):
            hex_hash(value)
    require(receipt['manifest_sha256'] == w1.MANIFEST and receipt['mathlib_rev'] == w1.REV and
            receipt['embed_model_sha256'] == w1.MODEL and receipt['embed_model_id'] == 'Xenova/bge-small-en-v1.5' and
            receipt['embed_model_rev'] == 'ea104dacec62c0de699686887e3f920caeb4f3e3' and
            receipt['quantization'] == 'int8_symmetric_unit_norm')
    same(receipt['dims'], 384)
    same(receipt['row_count'], w1.CORPUS_ROWS)
    w2.verify_signature(pub, 'semantic-index', envelope)
    tool = g['mathlib_semantic']
    closed(tool, 'run_id command exit_code receipt_sha256 query query_sha256 hybrid results results_sha256 result_count')
    require(tool['command'] == 'mathlib-semantic' and tool['run_id'] == g['run_id'] and tool['receipt_sha256'] == index_sha)
    integer(tool['exit_code'], 0, 0)
    query = text(tool['query']).encode()
    require(len(query) <= 1024 and digest(query) == tool['query_sha256'] and type(tool['hybrid']) is bool)
    hits = w1.ranked(canonical(tool['results']), tool['hybrid'], limit=integer(tool['result_count'], 1, 50))
    same(sha(hits), tool['results_sha256'])


def optimization(a, b, index_sha, pub, policy):
    closed(a, CORE + ' baseline_audit_sha256 warm_solve_ms cold_provision_ms')
    p, _ = parent(a, BTN, pub)
    require(a['baseline_audit_sha256'] == BTN_AUDIT and a['mode'] == 'STANDARD' and
            p['stage_4_mode'] != 'imported_verified', 'not a fresh BTN proof')
    integer(a['warm_solve_ms'], 1, 1_442_000)
    integer(a['cold_provision_ms'], 0)
    closed(b, CORE + ' mathlib_semantic semantic_index run_ledger colab_egress leaf_audits critic_reviews committed_branch proof_graph')
    p, files = parent(b, ARO2, pub)
    semantic_use(b, index_sha, pub)
    require(digest(read(ROOT / 'scripts/ar-colab-worker.py')) == w2.WORKER_SHA)
    paid = w2.ledger(b['run_ledger'], p, pub)
    reviewed = critic(b, p, pub, policy)
    return egress(b, p, paid, reviewed, files)


def import_binding(role, p, pub, baseline):
    binding = decode(role)
    closed(binding, 'source_run_id source_provenance_sha256 source_audit_sha256 baseline_audit_sha256', 'source_provenance_json')
    require(canonical(binding).decode() == role and binding['source_run_id'] == QUASAR_RUN and
            binding['source_audit_sha256'] == QUASAR_AUDIT)
    hex_hash(binding['source_provenance_sha256'])
    same(binding['source_provenance_sha256'], baseline['proof_envelope_sha256'])
    hex_hash(binding['baseline_audit_sha256'])
    if 'source_provenance_json' not in binding:
        # Legacy attestations and v1 imports commit only the archive digest.
        require('inherited_open_prover_models' not in p, 'unauthenticated inherited compute')
        return binding
    raw = text(binding['source_provenance_json'])
    env = decode(raw)
    require(canonical(env).decode() == raw, 'noncanonical source proof')
    source = signed_provenance(env, pub, binding['source_run_id'], binding['source_provenance_sha256'], 'proved')
    require(source['challenge_sha256'] == p['challenge_sha256'] and source['audit_receipt_sha256'] == binding['source_audit_sha256']
            and sorted(source['contributing_families']) == p['contributing_families'], 'changed imported contribution')
    # Mirror ProofProvenance.SourceOpenProverModels, including a re-import.
    field = 'inherited_open_prover_models' if source['stage_4_mode'] == 'imported_verified' else 'open_prover_models'
    same(p.get('inherited_open_prover_models'), source.get(field))
    return binding


def quasar(g, pub, baseline):
    closed(g, CORE + ' metric solution_sources protected_public_decls_before protected_public_decls_after simplify_receipt run_ledger')
    p, final_files = parent(g, QUASAR, pub)
    original_files = file_inventory(baseline['solution_files'])
    require(len(original_files) == 9 and sum(f['loc'] for f in baseline['solution_files']) == 1937)
    require(g['metric'] == 'paper.AnalyzeSolutionBytes' and p['stage_4_mode'] == 'imported_verified')
    # Import re-verifies the original bytes. Its baseline audit is therefore NEW;
    # join it to the historical audit via the first signed import_event, not equality.
    prev = ''
    for seq, e in enumerate(rows(g['run_ledger']), 1):
        if seq == 1:
            closed(e, w2.LEDGER)
            require(e['schema_version'] == 'ar.import_event.v1' and e['event'] == 'import_event')
            stamp(e['timestamp_utc'])
            w2.verify_signature(pub, 'run-ledger', e)
            binding = import_binding(e['role'], p, pub, baseline)
        else:
            w2.ledger_entry(e, pub)
            require(e['event'] in ('simplify_launch', 'simplify_rollback', 'recovery_preserved_proved'))
        same(e['seq'], seq)
        require(e['prev_entry_sha256'] == prev and e['run_id'] == g['run_id'])
        prev = sha(e)
        if seq == p['ledger_head_seq']:
            same(prev, p['ledger_head_sha256'])
    require(len(g['run_ledger']) >= p['ledger_head_seq'] > 1)
    s = g['simplify_receipt']
    closed(s, 'schema_version outcome attempted findings_applied tier1_loc_before tier1_loc_after tier2_triggered '
           'tier2_passes tier2_loc_before tier2_loc_after decls_before decls_after anti_golf_pass comparator_pass '
           'leanchecker_pass sandbox_enforced sorry_count baseline_audit_sha256 final_audit_sha256 elapsed_ms')
    require(sha(s) == p['simplify_receipt_sha256'] and s['schema_version'] == 'ar.simplify_receipt.v1' and
            s['baseline_audit_sha256'] == binding['baseline_audit_sha256'] and s['final_audit_sha256'] == p['audit_receipt_sha256']
            and s['outcome'] in ('promoted', 'tier1_only') and all(s[k] is True for k in
            ('attempted', 'comparator_pass', 'leanchecker_pass', 'anti_golf_pass', 'sandbox_enforced')))
    integer(s['sorry_count'], 0, 0)
    integer(s['elapsed_ms'])
    integer(s['decls_before'], 1)
    integer(s['decls_after'], 1)
    require(type(s['tier2_triggered']) is bool and len(set(rows(s['findings_applied']))) == len(s['findings_applied']))
    require(all(text(f) for f in s['findings_applied']))
    integer(s['tier2_passes'], int(s['outcome'] == 'promoted'), 2)
    require(s['tier2_triggered'] or (s['tier2_passes'] == 0 and s['tier2_loc_before'] <= 300))
    if s['outcome'] == 'tier1_only':
        same(s['tier2_loc_after'], s['tier2_loc_before'])
    before = integer(s['tier1_loc_before'], 1937, 1937)
    middle = integer(s['tier1_loc_after'], 1, before)
    same(middle, s['tier2_loc_before'])
    after = integer(s['tier2_loc_after'], 1, middle)
    same(after, sum(f['loc'] for f in g['audit_receipt']['receipt']['solution_files']))
    require(10 * (before - after) >= before, 'insufficient net LOC reduction')
    protected = g['protected_public_decls_before']
    require(type(protected) is dict and protected)
    for key, decl in protected.items():
        file, name = key.split('\x00')
        require(text(name) and file in original_files and file in final_files)
        closed(decl, 'kind visibility interface_fingerprint active_context_fingerprint')
        require(decl['kind'] in ('theorem', 'lemma', 'def', 'abbrev', 'structure', 'class', 'inductive', 'instance', 'opaque')
                and decl['visibility'] in ('public', 'protected', 'private'))
        text(decl['interface_fingerprint'])
        require(type(decl['active_context_fingerprint']) is str)
    # protectedPublicDecls includes private dependencies of public interfaces.
    target = g['audit_receipt']['receipt']['resolved_proof_decl']
    require(any(key.split('\x00')[1] == target and d['visibility'] != 'private' for key, d in protected.items()),
            'missing protected Quasar target')
    same(g['protected_public_decls_after'], protected)
    return {'loc_before': before, 'loc_after': after, 'net_reduction': (before - after) / before}


RECOVERY_INPUT = ('run_id proof_envelope_sha256 signal signal_utc session_name command before after '
                  'recover_exit_code orphan_sessions')


def recovery(event, signal, pub, observed):
    """The controller observes the signal; the run must independently prove teardown."""
    closed(event, RECOVERY_INPUT + ' mode proof_envelope run_ledger settlement pipeline_check')
    name, run = event['session_name'], event['run_id']
    require(re.fullmatch('ar-leaf-' + digest(run.encode())[:8] + '-[a-z0-9]{8}', name))
    same(pick(event, 'signal command before after recover_exit_code orphan_sessions'),
         dict(signal=signal, command='colab sessions', before=[name], after=[], recover_exit_code=0, orphan_sessions=0))
    same(event['pipeline_check'], report(4))
    p = provenance(event, pub, 'interrupted')
    settlement = event['settlement']
    require(settlement['schema_version'] == 'ar.colab_egress.v1' and settlement['phase'] == 'session_settled' and
            settlement['run_id'] == run and settlement['session_name'] == name and settlement['allow_colab_prover'] is True and
            settlement['authorization_source'] in ('cli_flag', 'intake_opt_in'))
    if 'gpu_cascade_reason' in settlement:
        require(settlement['gpu'] == 'L4' and settlement['gpu_cascade_reason'] in GPU_CASCADE_REASONS, 'invalid GPU cascade')
    epoch = integer(settlement['epoch'], 1)
    h = w2.event_digest(settlement)
    same(settlement['egress_event_sha256'], h)
    charge = w2.settlement(settlement)
    key = colab_model(settlement, unstarted=settlement['effective_dtype'] == 'uninitialized')
    require(any(colab_model(m, 'model_id', m['effective_dtype'] == 'uninitialized') == key and
                m['cumulative_cu_milli'] >= charge for m in p['open_prover_models']), 'unbilled recovery')
    require(stamp(settlement['session_started_utc']) <= stamp(event['signal_utc']) <= stamp(settlement['session_stopped_utc']),
            'signal outside session')
    ledger = rows(event['run_ledger'])
    terminal = ledger[-1]
    prev, commits = '', []
    for seq, e in enumerate(ledger, 1):
        w2.ledger_entry(e, pub)
        require(e['run_id'] == run and e['seq'] == seq and e['prev_entry_sha256'] == prev, 'broken recovery chain')
        prev = sha(e)
        if e['event'] == 'colab_session_settled' and e['controller_tab_id'] == name:
            commits.append(e)
        if e['event'] == 'recovery_interrupted':
            same(seq, len(ledger))
    require(len(ledger) == p['ledger_head_seq'] and prev == p['ledger_head_sha256'] and
            terminal['event'] == 'recovery_interrupted' and terminal['epoch'] == epoch and len(commits) == 1,
            'missing recovery terminal')
    commit, = commits
    require(commit['artifact_sha256'] == h and commit['epoch'] == epoch and commit['role'] == 'leaf-prover' and
            commit['family'] == '' and commit['timestamp_utc'] == settlement['timestamp_utc'] and
            stamp(commit['timestamp_utc']) <= stamp(terminal['timestamp_utc']) <= observed, 'unbound session settlement')


def colab(g, pub):
    closed(g, 'usage boundary recovery')
    usage = g['usage']
    closed(usage, 'command exit_code balance_mcu active_assignments timestamp_utc')
    same(usage['command'], 'colab usage')
    integer(usage['exit_code'], 0, 0)
    integer(usage['balance_mcu'], 1)
    integer(usage['active_assignments'], 0, 0)
    observed = stamp(usage['timestamp_utc'])
    # Actual STANDARD selection: an unverified 32B preflight falling back to
    # 8B must not be reported as 32B. One cent is ten, not one, milli-CU.
    same(g['boundary'], [{'balance_mcu': 1_375_000, 'tier': 'tier_8b'},
                         {'balance_mcu': 1_375_010, 'tier': 'tier_32b'}])
    closed(g['recovery'], 'SIGTERM SIGKILL')
    seen = set()
    for signal, event in g['recovery'].items():
        session = event['session_name']
        require(session not in seen, 'reused recovery session')
        seen.add(session)
        recovery(event, signal, pub, observed)


def challenge_open(spec, symbols):
    """Only plain namespace opens bring unqualified constants into scope."""
    match = re.fullmatch(r'([^()]+?)(?:\s+hiding\s+([^()]+)|\s*\(([^()]*)\))?', spec.strip())
    if not match:
        return set()
    namespaces = match[1].split()
    if 'Challenge' not in namespaces or {'scoped', 'renaming', 'in'} & set(namespaces):
        return set()
    if match[3] is not None:
        return symbols.intersection(match[3].split())
    return symbols.difference((match[2] or '').split())


def binder_names(signature):
    groups = re.findall(r'[(\[{⦃∀∃]\s*(' + lsp.IDENT + r'(?:\s+' + lsp.IDENT + r')*)\s*:(?!=)', signature)
    return {name for group in groups for name in group.split()}


def vault_context(mask, commands, target, symbols):
    # Imports belong to the module header, never inside a namespace or section.
    header = mask[:commands[0].start()]
    require(re.search(r'(?m)^[ \t]*(?:public[ \t]+)?import[ \t]+Challenge[ \t]*$', header), 'missing import Challenge')
    scopes = [('', set(), set())]  # namespace component, opens, section variables
    declarations = set()
    cursor = 0
    for i, cmd in enumerate(commands):
        scope = cmd['scope']
        if scope == 'namespace':
            require(cmd['name'] and 'Challenge' not in cmd['name'].split('.'), 'local Challenge namespace')
        elif not scope:
            name = lsp.DECL_NAME.match(mask, cmd.end())
            if name:
                parts = tuple(name['name'].split('.'))
                require('Challenge' not in parts[:-1], 'local Challenge declaration')
                if i < target:
                    namespace = tuple(s[0] for s in scopes if s[0])
                    declarations.add(parts[1:] if len(parts) > 1 and parts[0] == '_root_' else namespace + parts)
        # Reject Challenge redeclarations anywhere, but only resolve names at the target.
        if i > target:
            continue
        gap = mask[cursor:cmd.start()]
        cursor = cmd.end()
        _, opened, variables = scopes[-1]
        for match in re.finditer(r'(?m)^[ \t]*open[ \t]+(.+)$', gap):
            spec = match[1].strip()
            if re.search(r'\s+in$', spec):  # A command-local open cannot leak to a later theorem.
                if i != target or gap[match.end():].strip():
                    continue
                spec = spec[:-2]
            opened.update(challenge_open(spec, symbols))
        for group in re.findall(r'(?m)^[ \t]*variable[ \t]+(.+)$', gap):
            variables.update(binder_names(group))
        if scope == 'end':
            # A dotted section name labels one scope, unlike a dotted namespace.
            count = len((cmd['name'] or '').split('.')) if scopes[-1][0] else 1
            require(count < len(scopes), 'unbalanced Vault scope')
            del scopes[-count:]
        elif scope:
            for part in cmd['name'].split('.') if scope == 'namespace' else ['']:
                scopes.append((part, set(), set()))
    namespace = tuple(s[0] for s in scopes if s[0])
    # Declarations survive a section end and are visible again in a reopened namespace.
    shadowed = {d[-1] for d in declarations if d[:-1] == namespace[:len(d) - 1]}
    shadowed.update(name for _, _, variables in scopes for name in variables)
    return {name for _, opened, _ in scopes for name in opened}, shadowed


def lemma_probe(source, decl, challenge):
    """Instrument just the authenticated declaration, never a caller's test goal."""
    sandbox.assert_static_safe(source, allow_sorry=False, label='vault')
    mask = sandbox.strip_lean_comments_and_strings(source, preserve_offsets=True)
    require(not LEAN_EXIT.search(mask), 'early Lean termination')
    names = [item['name'] for item in lsp.screen_files({'Vault.lean': source})]
    require(names.count(decl) == 1)
    commands = list(lsp.COMMAND.finditer(mask))
    targets = [i for i, cmd in enumerate(commands) if cmd['decl']]
    require(len(targets) == len(names))
    i = targets[names.index(decl)]
    start = commands[i].start()
    limit = commands[i + 1].start() if i + 1 < len(commands) else len(mask)
    name_end = lsp.DECL_NAME.match(mask, commands[i].end()).end()
    _, delimiter = lsp._header(mask, name_end, limit)
    opening = re.compile(r':=\s*by\b').match(mask, delimiter)
    loc = sum(bool(line.strip()) for line in mask[start:limit].splitlines())
    require(loc >= 8 and opening, 'trivial or unsupported Vault lemma')
    symbols = set(re.findall(r'(?m)^def (\w+)', challenge.decode()))
    opened, shadowed = vault_context(mask, commands, i, symbols)
    signature = mask[name_end:delimiter]
    shadowed.update(binder_names(signature))
    visible = opened - shadowed
    visible.update('_root_.Challenge.' + s for s in symbols)
    if 'Challenge' not in shadowed:
        visible.update('Challenge.' + s for s in symbols)
    refs = re.findall(rf"(?<![\w'!?.]){lsp.NAME}(?![\w'!?.])", signature)
    require(visible.intersection(refs), 'no frozen Challenge symbol in Vault statement')
    # A guard fails compilation precisely if its tactic discharges every goal.
    # Compiling the original proof afterwards avoids treating tool errors as
    # evidence that a tactic failed. Comments and blank lines cannot pad LOC.
    cut = opening.end()
    proof = source[cut:limit].strip('\n')
    indent = re.match(r'[ \t]*', proof).group()
    indent = indent if len(indent) >= 2 else '  '
    guards = ''.join(f'{indent}fail_if_success (solve | {t})\n' for t in TACTICS)
    return loc, source[:cut] + '\n' + guards + indent + proof.lstrip() + '\n' + source[limit:]


def vault(g, p, challenge):
    closed(g, 'slug index receipt source probe')
    idx = g['index']
    closed(idx, 'schema_version entries')
    require(idx['schema_version'] == 'ar.lemma_vault.v1' and sha(idx) == p['lemma_vault_index_sha256'])
    entries, decls = {}, set()
    for e in rows(idx['entries']):
        closed(e, 'slug original_slug branch_id decl original_sha256 source_sha256 expected_type_sha256 receipt_sha256')
        original, slug, decl = e['original_slug'], e['slug'], e['decl']
        require(re.fullmatch(r'[a-z][a-z0-9_]{0,31}', original) and slug not in entries and decl not in decls and
                re.fullmatch(r'fast_pass|b(?:0[1-9]|[1-9][0-9])', e['branch_id']) and
                re.fullmatch(r"Solution\.Vault\." + re.escape(slug) + r"(?:\.[a-zA-Z_][a-zA-Z0-9_']*)+", decl))
        for k in ('original_sha256', 'source_sha256', 'expected_type_sha256', 'receipt_sha256'):
            hex_hash(e[k])
        if original == slug:
            same(e['original_sha256'], e['source_sha256'])
        else:
            same(slug, original + '_' + e['original_sha256'][:8])
        entries[slug] = e
        decls.add(decl)
    entry = entries[g['slug']]
    r = g['receipt']
    closed(r, 'schema_version expected_type_sha256 audit')
    require(sha(r) == entry['receipt_sha256'] and r['schema_version'] == 'ar.lemma_receipt.v1' and
            r['expected_type_sha256'] == entry['expected_type_sha256'] and r['audit']['target_decl'] == entry['decl'] and
            entry['decl'].startswith('Solution.Vault.' + g['slug'] + '.') and digest(g['source'].encode()) == entry['source_sha256'])
    same(audit(r['audit'], MOONSHOT, helper=True), {'Solution/Vault/' + g['slug'] + '.lean': entry['source_sha256']})
    same(r['audit']['solution_files'][0]['loc'], physical_loc(g['source'].encode()))
    if 'expected_type_sha256' in r['audit']:
        same(r['audit']['expected_type_sha256'], entry['expected_type_sha256'])
    loc, probe = lemma_probe(g['source'], entry['decl'], challenge)
    same(g['probe'], {'loc': loc, 'probe_sha256': digest(probe.encode()), 'exit_code': 0,
                      'sandbox_enforced': True, 'tactics_solved': {t: False for t in TACTICS}})


BINDINGS = ('run_id round venue_profile audit_receipt_sha256 challenge_sha256 paper_tex_sha256 references_bib_sha256 '
            'paper_pdf_sha256 claim_map_sha256 table_metrics_sha256 defense_ru_sha256 source_extracts_sha256 '
            'proof_profile_sha256 mode_decision_sha256 bib_verification_sha256 pdf_visual_lint_sha256 explorer_draft_sha256 '
            'build_meta_sha256 contour0_receipt_sha256 prior_round_receipt_sha256 prior_rebuttal_delta_sha256')
ROLES = ('formalist', 'a_star', 'editor')
OUTCOMES = ('READY_FOR_ARXIV', 'ARCHIVE_ONLY')


def pc_round(pc, p, pub, policy):
    closed(pc, 'decision round_receipt reviews')
    decision, receipt = pc['decision'], pc['round_receipt']
    closed(decision, 'schema_version run_id sequence round outcome rejected_at_contour waivable executed_contours '
           'unexecuted_contours prev_decision_sha256 authorizing_waiver_sha256 checkpoint_sha256 round_receipt_sha256 '
           'build_meta_sha256 explorer_html_sha256 promoted_sha256 signature')
    closed(receipt, 'schema_version run_id round prev_round_receipt_sha256 checkpoint_sha256 build_meta_sha256 '
           'executed_contours unexecuted_contours downgrade_applied_in_round next_action signature')
    require(decision['schema_version'] == 'ar.pc_decision.v1' and receipt['schema_version'] == 'ar.round_receipt.v1'
            and decision['outcome'] in OUTCOMES and decision['run_id'] == p['run_id'] and
            decision['round_receipt_sha256'] == sha(receipt) and receipt['next_action'] == 'terminal')
    verify_v3(pub, 'pc-decision', decision)
    verify_v3(pub, 'round-receipt', receipt)
    common = 'run_id round checkpoint_sha256 build_meta_sha256 executed_contours unexecuted_contours'
    same(pick(decision, common), pick(receipt, common))
    integer(decision['round'], 1, 3)
    integer(decision['sequence'], 1, 7)
    integer(decision['rejected_at_contour'], -1, -1)
    hex_hash(decision['checkpoint_sha256'])
    require(decision['waivable'] is False and receipt['downgrade_applied_in_round'] is False)
    hex_hash(decision['explorer_html_sha256'])
    reviews = rows(pc['reviews'], 2)
    require(len(reviews) == (3 if decision['outcome'] == 'READY_FOR_ARXIV' else 2))
    same(receipt['executed_contours'], list(range(len(reviews) + 1)))
    same(receipt['unexecuted_contours'], list(range(len(reviews) + 1, 4)))
    sessions, families = set(), []
    bindings = reviews[0]['bindings']
    closed(bindings, BINDINGS, 'citations_trace_sha256')
    same(pick(bindings, 'run_id round build_meta_sha256'), pick(decision, 'run_id round build_meta_sha256'))
    require(bindings['challenge_sha256'] == MOONSHOT and bindings['audit_receipt_sha256'] == p['audit_receipt_sha256']
            and bindings.get('citations_trace_sha256', '') == p['citations_trace_sha256'] and
            bindings['prior_round_receipt_sha256'] == receipt['prev_round_receipt_sha256'])
    for k, v in bindings.items():
        if k.endswith('_sha256') and not (k.startswith('prior_') and v == ''):
            hex_hash(v)
    promoted = {}
    for i, r in enumerate(reviews):
        closed(r, 'schema_version role round family model session_id bindings verdict report_sha256 structured_output_sha256 structured_output_schema signature')
        family, model, session = r['family'], r['model'], text(r['session_id'])
        require(family in PC and family not in p['contributing_families'] and model == PC[family] and
                policy['model_family_map'][model] == family and session not in sessions, 'PC independence')
        require(r['schema_version'] == 'ar.pc_review.v1' and r['role'] == ROLES[i] and
                r['structured_output_schema'] == ('ar.statement_audit.v1', 'ar.a_star_audit.v1', 'ar.editor_audit.v1')[i]
                and r['verdict'] == (decision['outcome'] if i == 1 else 'APPROVE'))
        same(r['round'], decision['round'])
        same(r['bindings'], bindings)
        hex_hash(r['report_sha256'])
        hex_hash(r['structured_output_sha256'])
        verify_v3(public_key(policy['redteam_pubs'][family]), 'pc-review', r)
        promoted[f'c{i+1}_review.json'] = sha(r)
        promoted[('FORMALIST_AUDIT.md', 'REFEREE_AUDIT.md', 'EDITOR_AUDIT.md')[i]] = r['report_sha256']
        promoted[('statement_audit.json', 'a_star_audit.json', 'editor_audit.json')[i]] = r['structured_output_sha256']
        sessions.add(session)
        families.append(family)
    require(set(families[:2]) == PC.keys())
    if 'DEFENSE_RU.md' in decision['promoted_sha256']:
        promoted['DEFENSE_RU.md'] = bindings['defense_ru_sha256']
    same(decision['promoted_sha256'], promoted)
    return bindings


def publication(g, p, pub, policy):
    bindings = pc_round(g['pc'], p, pub, policy)
    same(g['stage7'], report(7))
    aro = g['aro_bench']
    closed(aro, 'contour0 normal_sha256 optimized_sha256 table_check_exit_code')
    env = aro['contour0']
    closed(env, 'receipt signature')
    c = env['receipt']
    closed(c, 'schema_version run_id round build_meta_sha256 c0_attempt_sha256 c0_status table_replays secret_redaction_checked pages')
    require(c['schema_version'] == 'ar.contour0_receipt.v1' and c['c0_status'] == 'PASS' and
            c['secret_redaction_checked'] is True and sha(env) == bindings['contour0_receipt_sha256'])
    same(pick(c, 'run_id round build_meta_sha256'), pick(bindings, 'run_id round build_meta_sha256'))
    hex_hash(c['c0_attempt_sha256'])
    for number, page in enumerate(rows(c['pages']), 1):
        closed(page, 'page path sha256')
        same(page['page'], number)
        text(page['path'])
        hex_hash(page['sha256'])
    verify_v3(pub, 'contour0-receipt', c, env['signature'])
    metrics = bindings['table_metrics_sha256']
    same(c['table_replays'], [dict(authority='aro_bench_oracle', producer='aro-bench', label='tab:aro-bench',
                                   script_sha256=ARO_SCRIPT, metrics_sha256=metrics, optimized_metrics_sha256=metrics)])
    require(digest(read(ROOT / 'scripts/ar-aro-bench.py')) == ARO_SCRIPT and
            aro['normal_sha256'] == aro['optimized_sha256'] == metrics, 'ARO dual replay mismatch')
    integer(aro['table_check_exit_code'], 0, 0)
    doc = g['export_docx']
    closed(doc, 'schema_version run_id effective_verdict decision_sha256 final_round build_meta_sha256 paper_tex_sha256 '
           'docx_sha256 omml_math_count bib_entry_count cyrillic_source_words cyrillic_preserved_words unresolved_refs '
           'run_dir_unchanged pandoc_version pandoc_sha256')
    same(pick(doc, 'run_id build_meta_sha256 paper_tex_sha256'), pick(bindings, 'run_id build_meta_sha256 paper_tex_sha256'))
    same(doc['final_round'], bindings['round'])
    decision = g['pc']['decision']
    require(doc['schema_version'] == 'ar.export_docx.v1' and doc['effective_verdict'] == decision['outcome'] and
            doc['decision_sha256'] == sha(decision) and doc['run_dir_unchanged'] is True and
            doc['pandoc_sha256'] == PANDOC and text(doc['pandoc_version']))
    hex_hash(doc['docx_sha256'])
    integer(doc['omml_math_count'], 1)
    integer(doc['bib_entry_count'], 1)
    integer(doc['unresolved_refs'], 0, 0)
    source = integer(doc['cyrillic_source_words'], 1)
    require(10 * integer(doc['cyrillic_preserved_words'], 1, source) >= 9 * source, 'lost Cyrillic words')


def case4(g, pub, policy):
    closed(g, CORE + ' colab vault pc stage7 aro_bench export_docx')
    challenge = fixture('case4_aro_moonshot.lean', MOONSHOT)
    require(len(challenge) == 3770 and g['mode'] == 'BOUNDED_MOONSHOT')
    p, _ = parent(g, MOONSHOT, pub)
    colab(g['colab'], pub)
    vault(g['vault'], p, challenge)
    publication(g, p, pub, policy)


def report(stage, mode='live'):
    return {'mode': mode, 'status': 'PASS', 'through_stage': stage}


def universal(g, revision):
    closed(g, 'docker_l1 host_lean_race venv_pytest range_hygiene archival_replay')
    commands = {'docker_l1': 'make verify-ci', 'host_lean_race': 'go test -tags=host_lean -race ./...',
                'venv_pytest': '.venv/bin/python -m pytest --require-complete engine/tests'}
    for key, command in commands.items():
        suite = g[key]
        closed(suite, 'git_head_sha command exit_code tests skipped', 'rootless offline image' if key == 'docker_l1' else '')
        require(suite['git_head_sha'] == revision and suite['command'] == command)
        integer(suite['exit_code'], 0, 0)
        integer(suite['tests'], 1)
        integer(suite['skipped'], 0, 0)
        if key == 'docker_l1':
            require(suite['rootless'] is True and suite['offline'] is True and suite['image'] == 'df3-l1-sandbox:local')
    h = g['range_hygiene']
    closed(h, 'base_sha head_sha violations')
    hex_hash(h['base_sha'], 40)
    require(h['head_sha'] == revision and h['base_sha'] != revision)
    integer(h['violations'], 0, 0)
    inventory, trees, manifests = {}, set(), set()
    for entry in rows(g['archival_replay']):
        name = entry['run_id']
        stage, challenge = ARCHIVES[name]
        extra = {BTN_RUN: ' audit_receipt_sha256', QUASAR_RUN: ' audit_receipt_sha256 proof_envelope_sha256 solution_files'}
        closed(entry, 'run_id through_stage challenge_sha256 archive_manifest_sha256 tree_sha256_before tree_sha256_after report'
               + extra.get(name, ''))
        if name == QUASAR_RUN:
            hex_hash(entry['proof_envelope_sha256'])
        require(name not in inventory and entry['challenge_sha256'] == challenge)
        if name in (BTN_RUN, QUASAR_RUN):
            same(entry['audit_receipt_sha256'], BTN_AUDIT if name == BTN_RUN else QUASAR_AUDIT)
        same(entry['through_stage'], stage)
        same(entry['report'], report(stage, 'archival'))
        hex_hash(entry['archive_manifest_sha256'])
        hex_hash(entry['tree_sha256_before'])
        require(entry['tree_sha256_before'] == entry['tree_sha256_after'], 'archive mutated')
        inventory[name] = entry
        trees.add(entry['tree_sha256_before'])
        manifests.add(entry['archive_manifest_sha256'])
    require(inventory.keys() == ARCHIVES.keys() and len(trees) == 5 and len(manifests) == 1, 'archive inventory mismatch')
    return inventory


def identity(gates, revision, policy):
    closed(gates, GATES)
    hex_hash(revision, 40)
    require(read(ROOT / 'VERSION') == (VERSION + '\n').encode())
    meta = gates['identity']
    closed(meta, 'git_head_sha engine_version binary_sha256 policy_sha256')
    require(meta['git_head_sha'] == revision and meta['engine_version'] == VERSION and sha(policy) == meta['policy_sha256'])
    hex_hash(meta['binary_sha256'])
    seen = set(ARCHIVES)
    recoveries = gates['case4']['colab']['recovery']
    closed(recoveries, 'SIGTERM SIGKILL')
    for run in [*(gates[case] for case in PROOFS), *recoveries.values()]:
        name = run['run_id']
        require(re.fullmatch('[a-z0-9][a-z0-9_-]{0,127}', name) and name not in seen, 'mixed run')
        seen.add(name)
        hex_hash(run['proof_envelope_sha256'])
    return trust(policy)


def evaluate(gates, revision, policy):
    pub = identity(gates, revision, policy)
    fixture('case2b_btn_aro2.lean', ARO2)
    archive = universal(gates['universal'], revision)
    same(gates['case1']['candidate']['binary_sha256'], gates['identity']['binary_sha256'])
    metrics = {'case1': case1(gates['case1'], revision), 'case3': quasar(gates['case3'], pub, archive[QUASAR_RUN])}
    case4(gates['case4'], pub, policy)
    metrics['verified_32b_calls'] = optimization(gates['case2a'], gates['case2b'],
                                               gates['case1']['semantic_receipt_sha256'], pub, policy)
    return {'schema_version': SCHEMA, 'engine_version': VERSION, 'git_head_sha': revision,
            'passed': True, 'metrics': metrics, 'gates': gates}


def validate_manifest(data, revision, policy):
    closed(data, 'schema_version engine_version git_head_sha passed metrics gates')
    require(data['schema_version'] == SCHEMA and data['engine_version'] == VERSION and data['git_head_sha'] == revision)
    result = evaluate(data['gates'], revision, policy)
    same(result, data)
    # A self-consistent probe digest or tactics_solved map cannot establish
    # that Lean accepted the guards. Never infer tactic failure from errors.
    gates = result['gates']
    replay_refutations(gates['case1'], result['metrics']['case1'])
    probe_vault(gates['case4']['vault'])
    baseline, = [a for a in gates['universal']['archival_replay'] if a['run_id'] == QUASAR_RUN]
    fingerprints, boundary = measure_solutions(gates['case3'], baseline)
    for key, value in fingerprints.items():
        same(gates['case3'][key], value)
    same(gates['case4']['colab']['boundary'], boundary)
    return result


# Live collection. None of the run-owned files may supply their own check reports.
def command(*args):
    return subprocess.check_output(args, cwd=ROOT, timeout=360, stderr=subprocess.DEVNULL)


def head():
    require(not command('git', 'status', '--porcelain'), 'dirty candidate')
    return w2.head()


def file_hash(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def tree_sha256(root):
    """Hash names, modes and content (including empty directories/files), never follow links."""
    inventory = {}

    def visit(path):
        st = path.lstat()
        name = path.relative_to(root).as_posix()
        if stat.S_ISDIR(st.st_mode):
            inventory[name] = [st.st_mode, 'dir']
            for child in path.iterdir():
                visit(child)
        else:
            require(stat.S_ISREG(st.st_mode), 'unsafe tree entry')
            inventory[name] = [st.st_mode, file_hash(path)]
        post = path.lstat()
        require((st.st_ino, st.st_ctime_ns) == (post.st_ino, post.st_ctime_ns), 'tree changed while reading')

    visit(root)
    return sha(inventory)


def compile_lean(path, source, challenge=None, decl=None):
    """The source is data: the existing minimal-root sandbox is mandatory."""
    root = ROOT / 'verification/lean'
    ctx = sandbox.resolve_sandboxed_lean_context(root)
    with tempfile.TemporaryDirectory() as tmp:
        src, out = Path(tmp) / 'src', Path(tmp) / 'out'
        src.mkdir()
        out.mkdir()
        spec = sandbox.SandboxSpec(work_dir=str(src), tmp_dir=str(out), sysroot=ctx.sysroot,
                                   lean_path=os.pathsep.join((str(out), ctx.lean_path)), lean_root=str(root),
                                   ro_binds=(*ctx.ro_binds, str(src)), rw_binds=(str(out),), lean_num_threads='2')

        def compile_file(name, data, *options):
            target = src / name
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
            result = sandbox.run_sandboxed_tool(spec, ctx.lean_bin, ['--root=' + str(src), *options, str(target)])
            require(result.sandbox_enforced and not result.timed_out and not result.output_truncated and
                    result.returncode == 0, 'Lean replay failed')
            if name == 'Challenge.lean':
                require(not (result.stdout + result.stderr).strip(), 'frozen Challenge diagnostics')

        if challenge is None:
            compile_file(path, source.encode())
            return
        require(re.fullmatch(r"Solution\.Vault\.[a-z0-9_]+(?:\.[a-zA-Z_][a-zA-Z0-9_']*)+", decl))
        compile_file('Challenge.lean', challenge, '-o', str(out / 'Challenge.olean'))
        module_path = Path(path).with_suffix('')
        require(path == 'Solution/Vault/' + decl.split('.')[2] + '.lean')
        olean = (out / module_path).with_suffix('.olean')
        olean.parent.mkdir(parents=True, exist_ok=True)
        compile_file(path, source.encode(), '-o', str(olean))
        # A textual `open Challenge` is insufficient: a local namesake can
        # shadow the symbol. Inspect the elaborated theorem type in a fresh
        # controller module, also ruling out an early exit before the probe.
        names = ', '.join('`Challenge.' + n for n in re.findall(r'(?m)^def (\w+)', challenge.decode()))
        mod = '.'.join(module_path.parts)
        check_type = f'''import Lean
import Challenge
import {mod}
open Lean
run_cmd do
  let env ← getEnv
  let some (.thmInfo info) := env.find? `{decl}
    | throwError "missing Vault theorem"
  unless env.getModuleIdxFor? `{decl} == env.getModuleIdx? `{mod} do
    throwError "Vault theorem not defined in Vault module"
  let some challengeMod := env.getModuleIdx? `Challenge | throwError "missing Challenge module"
  unless info.type.getUsedConstants.any (fun n => #[{names}].contains n && env.getModuleIdxFor? n == some challengeMod) do
    throwError "missing Challenge dependency"
'''
        compile_file('CheckVault.lean', check_type.encode())


def check_wave1_summary(summary, g, metrics):
    f, s = summary['falsifier'], summary['semantic']
    closed(f, 'verdicts verified_hard_prunes soft_warnings unsupported_rate restart_parity false_hard_prunes defects_warned passed')
    closed(s, 'receipt_sha256 row_count checks hybrid dense passed')
    same(f['verdicts'], {side: dict(Counter(pair[side]['screen']['verdict'] for pair in g['screens'].values()))
                         for side in ('baseline', 'candidate')})
    same(f['defects_warned'], metrics['SOFT_WARNING'])
    for field, expected in (('verified_hard_prunes', metrics['HARD_PRUNE']), ('soft_warnings', metrics['SOFT_WARNING']),
                            ('unsupported_rate', metrics['unsupported_rate']), ('false_hard_prunes', [])):
        same(f[field], expected)
    for mode, measurement in metrics['semantic'].items():
        same(s[mode], measurement)
    checks = s['checks']
    reasons = {'dirty_source': 'dirty or untracked Mathlib working tree',
               'coordinated_vectors': 'semantic sqlite digest rejected', 'unsigned_substitution': 'semantic receipt rejected',
               'fabricated_row': 'lexical inventory digest rejected', 'deleted_final_match': 'lexical inventory digest rejected'}
    closed(checks, set(reasons) | {'trust_init', 'offline_bwrap'})
    for key, reason in reasons.items():
        same(checks[key], {'exit': integer(checks[key]['exit'], 1), 'reason': reason})
    same(checks['trust_init'], {'scope': 'ephemeral', 'unchanged_keys': 6,
                                 'runner_sha256': digest(read(ROOT / 'scripts/ar-proof-runner.py'))})
    test = checks['offline_bwrap']
    closed(test, 'Test Action Elapsed')
    require(test['Test'] == 'TestHostSemanticMathlibPinnedModel' and test['Action'] == 'pass' and
            type(test['Elapsed']) in (float, int) and 0 <= test['Elapsed'] < math.inf)


def wave1(root, g, revision):
    closed(g, 'tree_sha256')
    same(tree_sha256(root), g['tree_sha256'])
    summary = decode(read(root / 'w1_eval_summary.json'))
    closed(summary, 'passed release_eligible full_run evaluator_sha256 fixtures_sha256 candidate baseline falsifier semantic')
    require(all(summary[k] is True for k in ('passed', 'release_eligible', 'full_run')) and
            summary['evaluator_sha256'] == digest(read(ROOT / 'scripts/ar-w1-eval.py')))
    require(summary['falsifier']['passed'] is True and summary['semantic']['passed'] is True)
    same(summary['semantic']['row_count'], w1.CORPUS_ROWS)
    g.update(pick(summary, 'fixtures_sha256 candidate baseline'))
    g.update(restart_parity=summary['falsifier']['restart_parity'], semantic_receipt_sha256=summary['semantic']['receipt_sha256'])
    falsifier = root / 'falsifier_eval'
    g['screens'] = {}
    for item in decode(fixture('w1_falsifier_20.json', FALSIFIER))['items']:
        name = item['id'] + '.json'
        pair = {side: decode(read(falsifier / side / name)) for side in ('baseline', 'candidate')}
        g['screens'][item['id']] = pair
        if 'kernel_replay_receipt' in pair['candidate']:
            same(decode(read(falsifier / 'receipts' / name)), pair['candidate']['kernel_replay_receipt'])
    g['semantic'] = {mode: {f'Q{i:02}': decode(read(root / 'semantic_eval' / mode / f'Q{i:02}.json'))
                            for i in range(1, 21)} for mode in ('hybrid', 'dense')}
    same(tree_sha256(root), g['tree_sha256'])
    metrics = case1(g, revision)
    check_wave1_summary(summary, g, metrics)
    expected = {'w1_eval_summary.json'}
    for side in ('candidate', 'baseline'):
        expected.update(f'falsifier_eval/{side}/{key}.json' for key in g['screens'])
    expected.update(f'falsifier_eval/receipts/{key}.json' for key in metrics['HARD_PRUNE'])
    for mode, results in g['semantic'].items():
        expected.update(f'semantic_eval/{mode}/{key}.json' for key in results)
    require({path.relative_to(root).as_posix() for path in root.rglob('*') if path.is_file()} == expected,
            'unexpected Wave 1 artifact')
    replay_refutations(g, metrics)


def replay_refutations(g, metrics):
    for key in metrics['HARD_PRUNE']:
        r = g['screens'][key]['candidate']['kernel_replay_receipt']
        compile_lean(r['verifier_receipt']['solution_files'][0]['path'], r['solution_source'])


def check(args, run, stage, archive=False):
    flags = []
    if archive:
        flags = ['--archive-manifest', args.archive_manifest]
        legacy = args.evidence_dir / 'legacy' / (run.name + '.json')
        if legacy.exists():
            flags += ['--legacy-attestation', legacy]
    actual = decode(command(args.binary, 'pipeline-check', '--through-stage', str(stage), '--json',
                            '--run-dir', run, '--clearance-policy', args.clearance_policy, *flags))
    same(actual, report(stage, 'archival' if archive else 'live'))
    return actual


def intake(run, challenge):
    require(digest(read(run / '01_intake/Challenge.lean')) == challenge, 'substituted Challenge.lean')
    problem = decode(read(run / '01_intake/problem.json'))
    require(problem['run_id'] == run.name and problem['challenge_sha256'] == challenge)
    return problem['mode']


def physical_loc(raw):
    # Exact nonempty physical-line rule in paper.AnalyzeSolutionBytes.
    return 1 + raw.rstrip(b'\n').count(b'\n')


def inventory(run, a):
    total = 0
    for f in a['solution_files']:
        require(re.fullmatch(r'Solution/(?:Vault/)?[A-Za-z0-9_]+\.lean', f['path']))
        raw = read(run / '04_proof' / f['path'])
        require(digest(raw) == f['sha256'])
        loc = physical_loc(raw)
        same(loc, f['loc'])
        total += loc
    return total


def archives(args):
    result = []
    manifest = digest(read(args.archive_manifest))
    # Freeze all five before the first command. A later replay must not be
    # able to change a sibling that has already passed its individual check.
    initial = {name: tree_sha256(args.runs_dir / name) for name in ARCHIVES}
    for name, (stage, challenge) in ARCHIVES.items():
        run = args.runs_dir / name
        before = initial[name]
        intake(run, challenge)
        # The production shared reader can create a missing lock in a writable
        # legacy run. Never grant that mutation on a historical inventory.
        proof = run / '04_proof'
        if stage >= 4 and not (proof / '.run_mutation.lock').exists():
            require(not proof.stat().st_mode & 0o222, 'archive must be read-only')
        entry = dict(run_id=name, challenge_sha256=challenge, through_stage=stage, archive_manifest_sha256=manifest,
                     tree_sha256_before=before, report=check(args, run, stage, archive=True))
        if name in (BTN_RUN, QUASAR_RUN):
            raw = read(run / '05_verify/audit-receipt.json')
            entry['audit_receipt_sha256'] = digest(raw)
            if name == QUASAR_RUN:
                a = decode(raw)
                require(len(a['solution_files']) == 9 and inventory(run, a) == 1937)
                source = proof / 'proof_provenance.json'
                if not source.exists():
                    # proof-import authenticates genuine legacy sources using
                    # the owner attestation, not a fabricated v4 envelope.
                    legacy = args.evidence_dir / 'legacy' / (name + '.json')
                    source = legacy if legacy.exists() else proof / 'legacy_run_attestation.json'
                entry.update(solution_files=a['solution_files'], proof_envelope_sha256=digest(read(source)))
        entry['tree_sha256_after'] = tree_sha256(run)
        same(before, entry['tree_sha256_after'])
        same(manifest, digest(read(args.archive_manifest)))
        result.append(entry)
    return result


def collect_leaf(stage, g):
    def artifacts(name):
        return {f.name: w2.canonical_file(f) for f in (stage / name).iterdir()}

    g.update(run_ledger=w2.jsonl(stage / 'run_ledger.jsonl'), colab_egress=w2.jsonl(stage / 'colab_egress.jsonl'),
             proof_graph=w2.canonical_file(stage / 'proof_graph.json'), leaf_audits=artifacts('leaf_audits'),
             critic_reviews=artifacts('critic_reviews'))
    plan = w2.canonical_file(stage / 'blueprint_plan.json')
    files = file_inventory(g['audit_receipt']['receipt']['solution_files'])
    p = g['proof_envelope']['provenance']
    declarations = verified_declarations(g['proof_graph'], p, files, g['audit_receipt']['receipt']['resolved_proof_decl'])
    epoch = max(e['epoch'] for e in g['run_ledger'] if e['event'] == 'epoch_reserved')
    final_events = {r['egress_event_sha256'] for r in g['colab_egress'] if r['phase'] == 'complete' and r['epoch'] == epoch}
    candidates = {b['branch_id'] for m in p['open_prover_models'] if (m['model_id'], m['model_revision_sha']) == GOEDEL
                  for b in m['verified_leaf_bindings'] if b['egress_event_sha256'] in final_events and
                  (b['assembled_file'], b['leaf_decl']) in declarations and files[b['assembled_file']] == b['assembled_file_sha256']}
    reviews = {sha(r) for r in g['critic_reviews'].values() if r['verdict'] != 'INCONCLUSIVE_FALLBACK' and r['wave_epoch'] == epoch}
    matches = [b for b in plan['branches'] if b.get('critic_review_sha256') in reviews and b['branch_id'] in candidates]
    g['committed_branch'] = rows(matches)[0]


def collect_semantic(args, g, wave):
    tool = g['mathlib_semantic']
    closed(tool, 'run_id command exit_code receipt_sha256 query query_sha256 hybrid results_sha256 result_count')
    require(type(tool['hybrid']) is bool and len(text(tool['query']).encode()) <= 1024 and
            tool['query_sha256'] == digest(tool['query'].encode()) and tool['run_id'] == g['run_id'])
    trust_dir = args.clearance_policy.parent
    index = trust_dir / 'mathlib-index' / (w1.SEMANTIC + '.receipt.json')
    g['semantic_index'] = w2.canonical_file(index)
    same(sha(g['semantic_index']), tool['receipt_sha256'])
    same(wave['semantic_receipt_sha256'], tool['receipt_sha256'])

    def query(text, hybrid, limit):
        raw = command(args.binary, 'mathlib-semantic', '--trust-dir', trust_dir, '--lean-root', ROOT / 'verification/lean',
                      '--query=' + text, '--limit', str(limit), '--hybrid=' + str(hybrid).lower())
        return w1.ranked(raw, hybrid, limit=limit)

    tool['results'] = query(tool['query'], tool['hybrid'], integer(tool['result_count'], 1, 50))
    same(sha(tool['results']), tool['results_sha256'])
    # Self-consistent scores do not establish that the signed index actually
    # returned the submitted ranking. Replay both modes of every frozen query.
    for mode, results in wave['semantic'].items():
        for row in results.values():
            same(query(row['query'], mode == 'hybrid', 10), row['top10'])
    same(digest(read(index)), tool['receipt_sha256'])


def collect_recovery(args, cu, snapshots):
    closed(cu, 'recovery')
    for event in cu['recovery'].values():
        closed(event, RECOVERY_INPUT)
        run = args.runs_dir / event['run_id']
        snapshots[run.name] = tree_sha256(run)
        stage = run / '04_proof'
        env = w2.canonical_file(stage / 'proof_provenance.json')
        same(sha(env), event['proof_envelope_sha256'])
        p = env['provenance']
        event['mode'] = intake(run, p['challenge_sha256'])
        event['pipeline_check'] = check(args, run, 4)
        records = w2.jsonl(stage / 'colab_egress.jsonl')
        same(digest(b''.join(canonical(r) + b'\n' for r in records)), p['colab_egress_sha256'])
        settlement, = [r for r in records if r['phase'] == 'session_settled' and r['session_name'] == event['session_name']]
        event.update(proof_envelope=env, settlement=settlement, run_ledger=w2.jsonl(stage / 'run_ledger.jsonl'))


def collect_vault(stage, v):
    closed(v, 'slug')
    slug = v['slug']
    require(re.fullmatch(r'[a-z][a-z0-9_]{0,31}(?:_[0-9a-f]{8})?', slug))
    folder = stage / 'lemma_vault'
    v['index'] = w2.canonical_file(folder / 'index.json')
    entry, = [e for e in v['index']['entries'] if e['slug'] == slug]
    hex_hash(entry['source_sha256'])
    v['receipt'] = w2.canonical_file(folder / 'receipts' / (slug + '-' + entry['source_sha256'][:8] + '.json'))
    v['source'] = read(folder / (slug + '.lean')).decode()
    v['probe'] = probe_vault(v)


def probe_vault(v):
    challenge = fixture('case4_aro_moonshot.lean', MOONSHOT)
    decl = v['receipt']['audit']['target_decl']
    loc, probe = lemma_probe(v['source'], decl, challenge)
    compile_lean('Solution/Vault/' + v['slug'] + '.lean', probe, challenge, decl)
    return {'loc': loc, 'probe_sha256': digest(probe.encode()), 'exit_code': 0,
            'sandbox_enforced': True, 'tactics_solved': {t: False for t in TACTICS}}


def collect_paper(args, run, g):
    g['stage7'] = check(args, run, 7)
    decision = w2.canonical_file(run / '07_referee/pc_decision.json')
    folder = run / '07_referee/rounds' / ('r' + str(integer(decision['round'], 1, 3)))
    snapshot = folder / 'snapshot'
    g['pc'] = dict(decision=decision, round_receipt=w2.canonical_file(folder / 'round_receipt.json'),
                   reviews=[w2.canonical_file(folder / f'c{i}_review.json') for i in decision['executed_contours'] if i])
    c0 = w2.canonical_file(snapshot / 'contour0_receipt.json')
    script = ROOT / 'scripts/ar-aro-bench.py'
    require(digest(read(script)) == ARO_SCRIPT)
    with tempfile.TemporaryDirectory() as tmp:
        normal, optimized, docx = (Path(tmp) / name for name in ('normal.json', 'optimized.json', 'sealed.docx'))
        for output, opts in ((normal, ()), (optimized, ('-O',))):
            command(ROOT / '.venv/bin/python', '-B', *opts, script, '--emit-table-metrics', output)
        require(read(normal) == read(optimized) == read(snapshot / 'table_metrics.json'))
        result = command(args.binary, 'table-check', '--producer', 'aro-bench', '--label', 'tab:aro-bench',
                         '--metrics', normal, '--tex', snapshot / 'paper.tex')
        require(result.strip() == b'TABLE CHECK OK aro-bench tab:aro-bench')
        g['aro_bench'] = dict(contour0=c0, normal_sha256=file_hash(normal), optimized_sha256=file_hash(optimized),
                              table_check_exit_code=0)
        g['export_docx'] = decode(command(args.binary, 'export-docx', '--run-dir', run, '--out', docx,
                                          '--clearance-policy', args.clearance_policy, '--pandoc-sha256', PANDOC, '--json'))
        same(g['export_docx']['docx_sha256'], digest(read(docx)))


# The production declaration scanner is deliberately package-private. A Go
# overlay exposes it only to this offline, one-shot measurement, without a
# second Lean parser or changes to the checkout. Evidence is data, never Go.
MEASURE_GO = r'''package proof

import (
    "encoding/json"
    "os"
    "testing"
    "autoresearcher/internal/paper"
)

func TestV050Measurements(t *testing.T) {
    check := func(err error) { if err != nil { t.Fatal(err) } }
    dir := os.Getenv("AR_MEASURE_DIR")
    data, err := os.ReadFile(dir + "/input.json")
    check(err)
    var trees map[string]map[string][]byte
    check(json.Unmarshal(data, &trees))
    result := map[string]any{}
    for side, files := range trees {
        protected, err := protectedPublicDecls(files)
        check(err)
        metrics := paper.AnalyzeSolutionBytes(nil, files)
        result[side] = map[string]any{"decls": protected, "loc": metrics.SolutionLOC, "count": metrics.SolutionDeclCount}
    }
    var boundary []map[string]any
    for _, balance := range []int64{1375000, 1375010} {
        s, err := SelectTier("STANDARD", balance, balance, 0)
        check(err)
        boundary = append(boundary, map[string]any{"balance_mcu": balance, "tier": s.TierName})
    }
    result["boundary"] = boundary
    out, err := json.Marshal(result)
    check(err)
    check(os.WriteFile(dir + "/result.json", out, 0600))
}
'''


def measure_go(trees):
    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp).resolve()
        (d / 'input.json').write_bytes(canonical({side: {k: base64.b64encode(v).decode() for k, v in files.items()}
                                                 for side, files in trees.items()}))
        probe = d / 'measure_test.go'
        probe.write_text(MEASURE_GO, encoding='utf-8')
        overlay = d / 'overlay.json'
        overlay.write_bytes(canonical({'Replace': {str(ROOT / 'internal/proof/v050_measure_test.go'): str(probe)}}))
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'GOROOT', 'GOPATH', 'GOMODCACHE', 'GOCACHE', 'GOTMPDIR', 'TMPDIR')
               if k in os.environ}
        env.update(GOPROXY='off', GOSUMDB='off', GOWORK='off', GOENV='off', GOTOOLCHAIN='local', GOTELEMETRY='off',
                   AR_MEASURE_DIR=str(d))
        subprocess.run(['go', 'test', '-mod=readonly', '-overlay=' + str(overlay), '-count=1', '-run=^TestV050Measurements$',
                        './internal/proof'], cwd=ROOT, env=env, check=True, capture_output=True, timeout=360)
        result = decode(read(d / 'result.json'))
        closed(result, {'before', 'after', 'boundary'})
        return result


def measure_solutions(g, baseline):
    sources = g['solution_sources']
    closed(sources, 'before after')
    trees = {}
    for side, receipt in (('before', baseline), ('after', g['audit_receipt']['receipt'])):
        closed(sources[side], file_inventory(receipt['solution_files']))
        trees[side] = {}
        for f in receipt['solution_files']:
            path = f['path']
            data = sources[side][path].encode()
            same(digest(data), f['sha256'])
            same(physical_loc(data), f['loc'])
            trees[side][path] = data
    observations = measure_go(trees)
    fingerprints = {}
    for side, key in (('before', 'tier1_loc_before'), ('after', 'tier2_loc_after')):
        measurement = observations[side]
        same(measurement['loc'], g['simplify_receipt'][key])
        same(measurement['count'], g['simplify_receipt']['decls_' + side])
        fingerprints['protected_public_decls_' + side] = {
            k: dict(kind=d['Kind'], visibility=d['Visibility'], interface_fingerprint=d['InterfaceFingerprint'],
                    active_context_fingerprint=d['ActiveContextFingerprint']) for k, d in measurement['decls'].items()}
    same(fingerprints['protected_public_decls_before'], fingerprints['protected_public_decls_after'])
    return fingerprints, observations['boundary']


def collect_measurements(args, gates, baseline):
    g = gates['case3']
    g['solution_sources'] = {}
    for side, run_id, receipt in (('before', QUASAR_RUN, baseline), ('after', g['run_id'], g['audit_receipt']['receipt'])):
        stage = args.runs_dir / run_id / '04_proof'
        g['solution_sources'][side] = {path: read(stage / path).decode() for path in file_inventory(receipt['solution_files'])}
    fingerprints, boundary = measure_solutions(g, baseline)
    g.update(fingerprints, metric='paper.AnalyzeSolutionBytes')
    cu = gates['case4']['colab']
    cu['boundary'] = boundary
    cu['usage'] = live_usage()


def live_usage():
    # Read-only observations only. The collector cannot allocate or stop a VM.
    transport = decode(read(ROOT / 'internal/proof/colab_runtime_matrix.json'))['transport']

    def lines(op):
        return [line for raw in command('colab', op).decode().splitlines() if (line := raw.strip()) and
                not line.startswith(tuple(transport['banner_prefixes']))]

    fields = {}
    for line in lines('usage'):
        matches = [(k, m[1]) for k in ('balance', 'rate', 'assignments')
                   if (m := re.fullmatch(transport['usage_' + k + '_regex'], line, re.ASCII))]
        (key, value), = matches
        require(key not in fields)
        fields[key] = value
    closed(fields, 'balance rate assignments')
    whole, _, fraction = fields['balance'].partition('.')
    balance = int(whole) * 1000 + int((fraction + '000')[:3])
    marker, = lines('sessions')
    require(marker.removeprefix('[colab] ') == transport['sessions_empty_marker'] and int(fields['assignments']) == 0,
            'active or unknown Colab session')
    return dict(command='colab usage', exit_code=0, balance_mcu=balance, active_assignments=0,
                timestamp_utc=datetime.now(timezone.utc).isoformat().replace('+00:00', 'Z'))


def collect(args, revision, policy, measurements):
    gates = decode(measurements)
    identity(gates, revision, policy)
    args.binary = Path(shutil.which(args.binary)).resolve(strict=True)
    same(file_hash(args.binary), gates['identity']['binary_sha256'])
    require(command(args.binary, 'version').decode().strip() == f'autoresearcher {VERSION} ({revision})')
    args.runs_dir = (args.runs_dir or args.evidence_dir / 'runs').resolve(strict=True)
    args.archive_manifest = (args.archive_manifest or args.evidence_dir / 'archive-manifest.json').absolute()
    require(not args.clearance_policy.resolve().is_relative_to(args.runs_dir), 'run-owned trust policy')
    u = gates['universal']
    closed(u, 'docker_l1 host_lean_race venv_pytest range_hygiene')
    base = u['range_hygiene']['base_sha']
    hex_hash(base, 40)
    command('git', 'merge-base', '--is-ancestor', base, revision)
    result = command(sys.executable, '-B', 'verification/gates/verify_public_hygiene.py', '--check-range', base + '..' + revision)
    require(result.strip().endswith(b', 0 violations'))
    u['archival_replay'] = archives(args)
    archive = universal(u, revision)
    wave1(args.evidence_dir / 'w1', gates['case1'], revision)
    extra = {'case2a': 'baseline_audit_sha256 warm_solve_ms cold_provision_ms', 'case2b': 'mathlib_semantic',
             'case3': '', 'case4': 'colab vault'}
    snapshots = {name: entry['tree_sha256_before'] for name, entry in archive.items()}
    for case, challenge in PROOFS.items():
        g = gates[case]
        closed(g, 'run_id proof_envelope_sha256 ' + extra[case])
        run = args.runs_dir / g['run_id']
        stage = run / '04_proof'
        snapshots[run.name] = tree_sha256(run)
        g['mode'] = intake(run, challenge)
        g['proof_envelope'] = w2.canonical_file(stage / 'proof_provenance.json')
        same(sha(g['proof_envelope']), g['proof_envelope_sha256'])
        g['pipeline_check'] = {'command': 'pipeline-check --through-stage 5', 'run_id': run.name,
                               'proof_envelope_sha256': g['proof_envelope_sha256'], 'report': check(args, run, 5)}
        a = w2.canonical_file(run / '05_verify/audit-receipt.json')
        if (stage / 'audit-receipt.json').exists():
            same(w2.canonical_file(stage / 'audit-receipt.json'), a)
        g['audit_receipt'] = {'passed': a['status'] == 'verified', 'receipt': a}
        inventory(run, a)
        if case == 'case2b':
            collect_leaf(stage, g)
            collect_semantic(args, g, gates['case1'])
        elif case == 'case3':
            g.update(run_ledger=w2.jsonl(stage / 'run_ledger.jsonl'), simplify_receipt=w2.canonical_file(stage / 'simplify_receipt.json'))
        elif case == 'case4':
            collect_recovery(args, g['colab'], snapshots)
            collect_vault(stage, g['vault'])
            collect_paper(args, run, g)
    collect_measurements(args, gates, archive[QUASAR_RUN])
    for name, before in snapshots.items():
        same(tree_sha256(args.runs_dir / name), before)
    same(digest(read(args.archive_manifest)), archive[QUASAR_RUN]['archive_manifest_sha256'])
    same(tree_sha256(args.evidence_dir / 'w1'), gates['case1']['tree_sha256'])
    same(file_hash(args.binary), gates['identity']['binary_sha256'])
    same(decode(read(args.clearance_policy)), policy)
    return gates


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument('--validate-manifest', type=Path)
    mode.add_argument('--evidence-dir', type=Path)
    parser.add_argument('--evidence-sha256', required=True, help='trusted input file digest, supplied out of band')
    parser.add_argument('--binary', default='autoresearcher')
    parser.add_argument('--runs-dir', type=Path)
    parser.add_argument('--archive-manifest', type=Path)
    parser.add_argument('--clearance-policy', type=Path, default=STATE / 'trust/clearance-policy.json')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args(argv)
    try:
        revision = head()
        args.clearance_policy = args.clearance_policy.absolute()
        if args.evidence_dir:
            args.evidence_dir = args.evidence_dir.resolve(strict=True)
        policy = decode(read(args.clearance_policy))
        require(not args.clearance_policy.resolve().is_relative_to(ROOT))
        source = args.validate_manifest or args.evidence_dir / 'measurements.json'
        data = read(source)
        require(digest(data) == args.evidence_sha256, 'untrusted evidence')
        if args.validate_manifest:
            result = validate_manifest(decode(data), revision, policy)
        else:
            result = evaluate(collect(args, revision, policy, data), revision, policy)
            args.out = args.out or STATE / 'v050-acceptance/ACCEPTANCE_MANIFEST.json'
        require(head() == revision and read(source) == data and decode(read(args.clearance_policy)) == policy,
                'moved candidate or input')
        receipt = canonical(result) + b'\n'
        require(len(receipt) <= 64 << 20, 'oversize manifest')
        if args.out:
            out = args.out.resolve()
            protected = [ROOT, STATE / 'trust', args.clearance_policy.resolve().parent]
            if args.runs_dir:
                protected.append(args.runs_dir.resolve())
            if args.evidence_dir:
                protected.extend((args.evidence_dir / name).resolve() for name in ('w1', 'legacy', 'runs'))
                require(out not in (args.archive_manifest.resolve(), args.binary))
            require(not args.out.is_symlink() and out != source.resolve() and
                    not any(out.is_relative_to(root) for root in protected), 'unsafe manifest destination')
            w2.save(args.out, result)
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, IndexError, AttributeError,
            OverflowError, RuntimeError, RecursionError):
        print('v0.5.0 rejected: invalid, stale or missing evidence', file=sys.stderr)
        return 1
    print('v0.5.0 PASS', revision, 'manifest_sha256=' + digest(receipt))
    return 0


if __name__ == '__main__':
    sys.exit(main())
