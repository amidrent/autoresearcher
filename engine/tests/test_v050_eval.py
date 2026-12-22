"""Frozen v0.5.0 acceptance vectors. No GPU, network, user keys or Python packages."""

import base64
from collections import Counter
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from functools import lru_cache
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('v050_eval', ROOT / 'scripts/ar-v050-eval.py')
ev = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ev)
REV = 'c' * 40
NOW = '2026-12-21T12:00:00Z'
KIMINA = ('AI-MO/Kimina-Prover-RL-1.7B', '1dfd2228afcc35b16eb008a81dfc2b2707750f78')
TINY = ('Goedel-LM/Goedel-Prover-V2-8B', 'dfd02e6271a58375dfbf3ece0175277cf6b6a89a')
LARGE = ('Goedel-LM/Goedel-Prover-V2-32B', '851bf85d329b0f819e1a44db30e05d16e07d15c0')
SOURCE = b'theorem parent : True := by trivial\n'
LEAF_SOURCE = ('namespace Solution.Main\n'
               'theorem lemma1 : ∀ n : ℕ, n ≤ n := by intro n; exact Nat.le_refl n\n'
               'theorem btn_aro2_ellipsoidal_aarc_duality : ∀ n : ℕ, n ≤ n := lemma1\n'
               'end Solution.Main\n').encode()
VAULT = '''import Challenge
namespace Solution.Vault.transfer
theorem fact (T : ℕ) (π : (Fin T → ℝ) → Fin T → ℝ)
    (h : Challenge.IsStatic T π) : Challenge.IsCausal T π := by
  obtain ⟨u, hu⟩ := h
  intro a b t _
  have left : π a = u := hu a
  have right : π b = u := hu b
  have hEq : π a = π b := left.trans right.symm
  exact congrFun hEq t
end Solution.Vault.transfer
'''


def encode(value):
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(',', ':')).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sha(value):
    return digest(encode(value))


def lines(values):
    return b''.join(encode(item) + b'\n' for item in values)


def put(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(value if type(value) is bytes else encode(value))


def audit(challenge, name, data=SOURCE, helper=False, file='Solution/Main.lean'):
    result = dict(schema_version='ar-v6.helper-audit.v1' if helper else 'ar-v6.audit.v1', status='verified',
                  failure_code='', challenge_path='Challenge.lean', challenge_sha256=challenge,
                  solution_files=[dict(path=file, sha256=digest(data), loc=1 + data.rstrip(b'\n').count(b'\n'))],
                  lean_version='Lean (version 4.35.0-rc2)', target_decl=name,
                  resolved_proof_decl=name if helper else 'Solution.Main.' + name,
                  resolved_goal_decl='V6Expected' if helper else 'Challenge.' + name,
                  axioms=['Classical.choice', 'Quot.sound', 'propext'], sorry_count=0, comparator_pass=True,
                  leanchecker_pass=True, sandbox_enforced=True, sandbox_backend='bwrap-unshare-net',
                  elapsed_ms=456, timestamp_utc=NOW)
    if not helper:
        result['challenge_decl'] = 'Challenge.' + name
    return result


def wave_one(index):
    names = ['w1_falsifier_20.json', 'w1_semantic_queries_20.json']
    hashes = {name: digest((ev.FIXTURES / name).read_bytes()) for name in names}
    items, queries = (json.loads((ev.FIXTURES / name).read_bytes()) for name in names)
    sources = [ev.w1.TRANSLATOR, ev.w1.SOLVER, 'scripts/ar-falsify-num.py', 'engine/v6/semantic_mathlib.py']
    old = {sources[0]: 'b08a089961e25ba2894721488f4d4d64605852e533a612db49e9daa6ed602ad3',
           sources[1]: '1f4b14c7485d069e7ff956b7fe9a8b7692ab1842cf79b3e4d6501619990d7c56'}
    active = {'a': 'active', 'b': 'active', 'c': 'active'}
    g = dict(tree_sha256=sha('w1'), fixtures_sha256=hashes, semantic_receipt_sha256=sha(index),
             baseline=dict(commit='fe4f429a8fc025f4545b367d0ce6bb10167dad10', binary_sha256=sha('old'), source_sha256=old),
             candidate=dict(commit=REV, binary_sha256=digest(b'candidate'),
                            source_sha256={k: digest((ROOT / k).read_bytes()) for k in sources}),
             restart_parity=dict(nodes_control=active, nodes_with_warning=active.copy(), pruned_control=0, pruned_with_warning=0,
                                 evidence=dict(Test='TestV4WarningRestartParity', Action='pass', Elapsed=0.5)),
             screens={}, semantic={})
    for item in items['items']:
        key, statement = item['id'], item['lean_statement']
        ref = dict(node_id=key, node_revision=1, lean_statement_sha256=digest(statement.encode()))
        s = dict(schema_version='ar.sublemma_screen.v1', branch_id='fast_pass', verdict='inconclusive_unsupported',
                 solver_backend='', sandbox_enforced=False, ir_sha256='', witness={}, witness_replayed=False,
                 evaluated_feasible_points=0, elapsed_ms=2, timestamp_utc=NOW, **ref)
        result = dict(screen=s, warnings=[], wall_ms=3, stderr='')
        g['screens'][key] = dict(baseline=deepcopy(result), candidate=result)
        s['schema_version'] = 'ar.sublemma_screen.v2'
        if item['group'] == 'U':
            continue
        ir = ev.lean['translate_lean_statement'](statement)
        s.update(verdict='inconclusive_unknown', ir_sha256=ev.lean['canonical_hash'](ir), solver_backend='z3', sandbox_enforced=True)
        if key in ('F1', 'F2'):
            witness = {'n': '3' if key == 'F1' else '1'}
            slug = 'ar_refute_' + ref['lean_statement_sha256'][:8]
            decl = f'Solution.Vault.{slug}.refutation'
            expected = ev.w1.expected_module(ir, statement)
            source = (expected.replace('def V6Expected : Prop :=', f'theorem {decl} :').rstrip() +
                      f" := by\n  intro h\n  have bad := h {witness['n']}\n  revert bad\n  decide\n")
            challenge = '-- ar-refutation-challenge\n'
            a = audit(digest(challenge.encode()), decl, source.encode(), True, 'Solution/Vault/' + slug + '.lean')
            a['expected_type_sha256'] = digest(expected.encode())
            r = dict(schema_version='ar.kernel_replay_receipt.v1', lean_statement=statement, challenge_source=challenge,
                     expected_type_source=expected, expected_type_sha256=a['expected_type_sha256'], solution_source=source,
                     source_sha256=digest(source.encode()), witness=witness.copy(), verifier_receipt=a, **ref)
            result['kernel_replay_receipt'] = r
            s.update(verdict='falsified', witness=witness, witness_replayed=True, kernel_replay_sha256=sha(r))
        if key == 'D1':
            s.update(verdict='inconclusive_empty_domain')
            warning_id = digest(f"fast_pass:D1:1:{ref['lean_statement_sha256']}:infeasible_hypotheses".encode())
            result['warnings'].append(dict(schema_version='ar.falsify_warning.v1', branch_id='fast_pass',
                warning_id='warn-' + warning_id, defect_class='infeasible_hypotheses', evidence_kind='exact_unsat',
                solver_backend='z3', ir_sha256=s['ir_sha256'], normalized_margin=0, normalized_hypothesis_residual=0,
                point_scale=1, detail='REDACTED', timestamp_utc=NOW, **ref))
    for mode, hits in (('hybrid', 16), ('dense', 14)):
        g['semantic'][mode] = {}
        for i, q in enumerate(queries['queries']):
            found = q['relevant_decls'][:1] if i < hits else []
            names = found + ['Other.decl' + str(n) for n in range(10 - len(found))]
            top = [dict(name=n, module='Mathlib', signature='True', line=1, score=1, sources=['semantic']) for n in names]
            g['semantic'][mode][q['id']] = dict(q, top10=top, hybrid=mode == 'hybrid', found=found,
                                               recall=len(found) / min(10, len(q['relevant_decls'])))
    return g


def quasar_trees():
    # Real Go scanner inputs with distinct public/private inventories at the LOC boundary.
    trees = {}
    for side, loc, count in [('before', 217, 30), ('after', 1743, 25)]:
        body = 'namespace Solution.Main\ntheorem quasar : True := by trivial\n'
        body += ''.join(f'private theorem helper{i} : True := by trivial\n' for i in range(1, count))
        body += 'end Solution.Main\n'
        trees[side] = {'Solution/Main.lean': (body + '-- text\n' * (loc - len(body.splitlines()))).encode()}
    for i in range(8):
        trees['before'][f'Solution/Q{i}.lean'] = b'-- text\n' * 215
    return trees


QUASAR_TREES = quasar_trees()


def universal():
    def suite(cmd, **kwargs):
        return dict(git_head_sha=REV, command=cmd, exit_code=0, tests=50, skipped=0, **kwargs)

    result = dict(docker_l1=suite('make verify-ci', rootless=True, offline=True, image='df3-l1-sandbox:local'),
                  host_lean_race=suite('go test -tags=host_lean -race ./...'),
                  venv_pytest=suite('.venv/bin/python -m pytest --require-complete engine/tests'),
                  range_hygiene=dict(base_sha='a'*40, head_sha=REV, violations=0), archival_replay=[])
    for name, (stage, challenge) in ev.ARCHIVES.items():
        entry = dict(run_id=name, challenge_sha256=challenge, through_stage=stage, archive_manifest_sha256=sha('manifest'),
                     tree_sha256_before=sha(name), tree_sha256_after=sha(name),
                     report=dict(mode='archival', status='PASS', through_stage=stage))
        if name == ev.BTN_RUN:
            entry['audit_receipt_sha256'] = ev.BTN_AUDIT
        elif name == ev.QUASAR_RUN:
            entry['audit_receipt_sha256'] = ev.QUASAR_AUDIT
            entry['proof_envelope_sha256'] = sha('archive-envelope')
            entry['solution_files'] = [dict(path=k, loc=len(raw.splitlines()), sha256=digest(raw))
                                       for k, raw in QUASAR_TREES['before'].items()]
        result['archival_replay'].append(entry)
    return result


def proof(case, name):
    run = 'new-' + case
    challenge = ev.PROOFS[case]
    mode = {'case2a': 'fast_pass', 'case3': 'imported_verified'}.get(case, 'blueprint_portfolio')
    a = audit(challenge, name, {'case2b': LEAF_SOURCE, 'case3': QUASAR_TREES['after']['Solution/Main.lean']}.get(case, SOURCE))
    p = dict(schema_version='ar.proof_provenance.v2', engine_version='0.5.0', run_id=run, challenge_sha256=challenge,
             prover_family='openai', strategist_family='', contributing_families=['openai'], stage_4_mode=mode,
             status='proved', authoritative=True, ledger_head_seq=1, ledger_head_sha256=sha('head'),
             run_meta_sha256=sha('meta'), guard_state_sha256=sha('guard'), proof_graph_sha256=sha('graph'),
             falsify_log_sha256=sha('log'), obstructions_sha256=sha('obs'), lemma_vault_index_sha256=sha('vault'),
             audit_receipt_sha256=sha(a), simplify_receipt_sha256=sha('simplify'), citations_trace_sha256='', barrier_report_sha256='')
    return dict(run_id=run, mode='STANDARD', proof_envelope={'provenance': p}, audit_receipt=dict(passed=True, receipt=a),
                pipeline_check=dict(command='pipeline-check --through-stage 5', run_id=run,
                                    report=dict(mode='live', status='PASS', through_stage=5)))


def winning_graph():
    nodes = []
    for line, name in enumerate(('lemma1', 'btn_aro2_ellipsoidal_aarc_duality'), 2):
        decl = 'Solution.Main.' + name
        nodes.append(dict(id='lean:' + decl, name=decl, kind='theorem', file='Solution/Main.lean',
                          start=line, end=line, deps=[], node_revision=1, lean_statement_sha256=sha(name),
                          blueprint_id='', lean_decl_id=decl, parent_node_id='', depth=0, status='verified',
                          branch_id='', critical=line == 3, live_source_path='04_proof/Solution/Main.lean',
                          source_sha256=digest(LEAF_SOURCE), sorry_count=0, obstruction_ids=[], vault_ref='', updated_utc=NOW))
    nodes[1]['deps'] = [nodes[0]['id']]
    return dict(schema_version='ar.proof_graph.v1', graph_version=3, checkpoint_event='proof_verified',
                phase='verified', max_concurrent_lean_procs=1, nodes=nodes)


def ledger_event(g, event, role, tab='', epoch=1, family='openai', **extra):
    entry = dict(schema_version='ar.import_event.v1' if event == 'import_event' else 'ar.run_ledger.v1',
                 run_id=g['run_id'], event=event, family=family, epoch=epoch, controller_tab_id=tab, role=role,
                 timestamp_utc=NOW, **extra)
    g.setdefault('run_ledger', []).append(entry)


def memoized_verifier(verify):
    # Negative cases replay the same signed graph many times. Invoke real
    # OpenSSL once per exact (principal, domain, message, signature) tuple;
    # exceptions are never cached. This cache exists only in this test module.
    @lru_cache(maxsize=128)
    def verified(pub, domain, message, signature):
        return verify(pub, domain, json.loads(message), signature)

    return lambda pub, domain, obj, signature=None: verified(pub, domain, encode(obj), signature)


class TestRelease(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.tmp = Path(tmp.name)
        cls.signatures = {}
        for module, name in ((ev, 'verify_v3'), (ev.w2, 'verify_signature')):
            cache = patch.object(module, name, memoized_verifier(getattr(module, name)))
            cache.start()
            cls.addClassCleanup(cache.stop)
        keys = {}
        for principal in ('owner', 'sweep', 'anthropic', 'deepseek', 'google', 'openai'):
            cls.openssl('genpkey', '-algorithm', 'Ed25519', '-out', principal)
            public = cls.openssl('pkey', '-in', principal, '-pubout', '-outform', 'DER')[-32:]
            keys[principal] = base64.b64encode(public).decode()
        cls.policy = dict(schema_version=3, sweep_pub=keys.pop('sweep'), owner_pub=keys.pop('owner'),
                          redteam_pubs=keys, model_family_map={'gpt-6.3-astra': 'openai', 'gemini-4-neon': 'google',
                          'deepseek-v4.1-flash': 'deepseek', 'claude-opus-5-5-high': 'anthropic'})
        cls.policy_path = cls.tmp / 'policy.json'
        put(cls.policy_path, cls.policy)
        btn = proof('case2a', 'btn_std_1')
        btn.update(warm_solve_ms=1_442_000, cold_provision_ms=1_700_000, baseline_audit_sha256=ev.BTN_AUDIT)
        cls.seal(btn)
        identity = dict(git_head_sha=REV, engine_version='0.5.0', policy_sha256=sha(cls.policy),
                        binary_sha256=digest(b'candidate'))
        receipt = dict(manifest_sha256=ev.w1.MANIFEST, mathlib_rev=ev.w1.REV, embed_model_sha256=ev.w1.MODEL,
                       embed_model_id='Xenova/bge-small-en-v1.5', embed_model_rev='ea104dacec62c0de699686887e3f920caeb4f3e3',
                       dims=384, quantization='int8_symmetric_unit_norm', row_count=219712, prelude_sha256=sha('prelude'),
                       declarations_sha256=sha('decls'), vectors_sha256=sha('vectors'), sqlite_sha256=sha('sqlite'),
                       loogle_sqlite_sha256=sha('loogle'))
        cls.index = dict(schema_version='ar.semantic_index_envelope.v1', receipt=receipt)
        cls.index['signature'] = cls.sign('semantic-index', cls.index)
        put(cls.tmp / 'mathlib-index' / (ev.w1.SEMANTIC + '.receipt.json'), cls.index)
        gates = dict(identity=identity, case1=wave_one(cls.index), case2a=btn, case2b=cls.leaf(), case3=cls.quasar(),
                     case4=cls.moonshot(), universal=universal())
        cls.manifest = ev.evaluate(gates, REV, cls.policy)
        cls.go_observations = ev.measure_go(QUASAR_TREES)

    @classmethod
    def openssl(cls, *args):
        return subprocess.check_output(['/usr/bin/openssl', *args], cwd=cls.tmp, timeout=10)

    @classmethod
    def sign(cls, domain, obj, key='sweep', version='v4'):
        unsigned = {k: v for k, v in obj.items() if k != 'signature'}
        message = f'autoresearcher/{version}/{domain}/v1\0'.encode() + encode(unsigned)
        if (key, message) not in cls.signatures:
            put(cls.tmp / 'message', message)
            sig = cls.openssl('pkeyutl', '-sign', '-rawin', '-inkey', key, '-in', 'message')
            cls.signatures[key, message] = base64.b64encode(sig).decode()
        return cls.signatures[key, message]

    @classmethod
    def seal(cls, g):
        env = g['proof_envelope']
        p = env['provenance']
        if 'run_ledger' in g:
            prev = ''
            for i, e in enumerate(g['run_ledger'], 1):
                e.update(seq=i, prev_entry_sha256=prev)
                e['signature'] = cls.sign('run-ledger', e)
                prev = sha(e)
            p.update(ledger_head_seq=len(g['run_ledger']), ledger_head_sha256=prev)
        if 'colab_egress' in g:
            p['colab_egress_sha256'] = digest(lines(g['colab_egress']))
            p['proof_graph_sha256'] = sha(g['proof_graph'])
        if 'simplify_receipt' in g:
            p['simplify_receipt_sha256'] = sha(g['simplify_receipt'])
        if 'audit_receipt' in g:
            p['audit_receipt_sha256'] = sha(g['audit_receipt']['receipt'])
        env['signature'] = cls.sign('proof-meta', p)
        g['proof_envelope_sha256'] = sha(env)
        if 'audit_receipt' in g:
            g['pipeline_check']['proof_envelope_sha256'] = sha(env)

    @classmethod
    def leaf(cls, attempts=((LARGE, True),)):
        g = proof('case2b', 'btn_aro2_ellipsoidal_aarc_duality')
        run = g['run_id']
        query = 'dual norm'
        hits = [dict(name='norm_nonneg', module='Mathlib', signature='0 ≤ ‖x‖', line=1, score=1, sources=['semantic'])]
        g.update(mathlib_semantic=dict(run_id=run, command='mathlib-semantic', exit_code=0, receipt_sha256=sha(cls.index),
                                      query=query, query_sha256=digest(query.encode()), hybrid=True, results=hits,
                                      results_sha256=sha(hits), result_count=1), semantic_index=deepcopy(cls.index),
                 proof_graph=winning_graph(), leaf_audits={}, colab_egress=[])
        p = g['proof_envelope']['provenance']
        p['open_prover_models'] = []
        ledger_event(g, 'contributor_enrolled', 'formalizer', epoch=0)
        ledger_event(g, 'epoch_reserved', 'blueprint_portfolio', family='')
        ledger_event(g, 'worker_launched', 'critic', 'critic1')
        ledger_event(g, 'worker_retired', 'critic', 'critic1')
        spec = ev.w1.request({'id': 'lemma1', 'lean_statement': '∀ n : ℕ, n ≤ n'})
        node = dict(node_id='lemma1', node_revision=1, parent_node_id='', depth=1, deps=[], critical=True,
                    lean_statement=spec['lean_statement'], tactic_family='arithmetic', falsify_spec=spec)
        branch = dict(branch_id='b01', lineage_id='l01', strategy_summary='bound', nodes=[node])
        role = dict(branch_id='b01', lineage_id='l01', revision=0, blueprint_sha256=sha(branch), verdict='PASS')
        review = dict(schema_version='ar.critic_review.v1', run_id=run, wave_epoch=1, critic_family='openai',
                      critic_model='gpt-6.3-astra', controller_tab_id='critic1', findings=[],
                      timestamp_utc='2026-12-21T11:59:50Z', **role)
        review['signature'] = cls.sign('critic-review', review)
        g['committed_branch'] = dict(branch, critic_review_sha256=sha(review))
        g['critic_reviews'] = {'1_l01_r0.json': review}
        p['critic_reviews_sha256'] = sha({'04_proof/critic_reviews/1_l01_r0.json': sha(review)})
        ledger_event(g, 'critic_reviewed', encode(role).decode(), 'critic1', artifact_sha256=sha(review))
        ledger_event(g, 'worker_launched', 'formalizer', 'formal1')
        ledger_event(g, 'worker_retired', 'formalizer', 'formal1')
        for e in g['run_ledger']:
            e['timestamp_utc'] = review['timestamp_utc']
        for i, ((repo, revision), solved) in enumerate(attempts, 1):
            small = repo == TINY[0]
            call = f'call{i:04}'
            name = 'ar-leaf-' + digest(run.encode())[:8] + '-' + call
            t4 = repo == KIMINA[0]
            model = dict(model_repo=repo, model_revision_sha=revision, gpu='T4' if t4 else 'L4' if small else 'H100',
                         effective_dtype='float16' if t4 else 'fp8_per_tensor')
            session = dict(schema_version='ar.colab_egress.v1', run_id=run, epoch=1, session_name=name,
                           allow_colab_prover=True, authorization_source='cli_flag', **model)
            if t4:
                session['gpu_cascade_reason'] = 'tier_8b_capacity_503'
            leaf = dict(call_id=call, branch_id='b01', node_id='b01:Solution/Main.lean#Solution.Main.lemma1',
                        node_revision=1, leaf_decl='Solution.Main.lemma1',
                        goal_sha256=spec['lean_statement_sha256'])
            intent = dict(phase='intent', sanitized_ok=True, prompt_sha256=sha('prompt'),
                          worker_script_sha256=digest((ROOT / 'scripts/ar-colab-worker.py').read_bytes()),
                          timestamp_utc='2026-12-21T11:59:55Z', **session, **leaf)
            complete = dict(intent, phase='complete', timestamp_utc=NOW, elapsed_ms=5000, candidates_returned=16,
                            candidates_attempted_compile=1)
            files = dict(candidate_sha256=sha('candidate'), assembled_file='Solution/Main.lean', assembled_file_sha256=digest(LEAF_SOURCE))
            if solved:
                a = dict(schema_version='ar.leaf_audit_receipt.v1', run_id=run, round=0, candidate_index=0,
                         isolated_passed=True, assembled_passed=True, sorry_before=1, sorry_after=0,
                         axioms=['Classical.choice'], verified_utc=NOW, **leaf, **files, **model)
                g['leaf_audits'][sha(a) + '.json'] = a
                complete.update(candidates_verified=1, selected_candidate_index=0, local_audit_receipt_sha256=sha(a))
            mcu = 25 if t4 else 50 if small else 250
            settle = dict(phase='session_settled', timestamp_utc='2026-12-21T12:00:01Z', session_started_utc='2026-12-21T11:59:00Z',
                          session_stopped_utc=NOW, elapsed_sec=60, conservative_rate_mcu_per_hr=1500 if t4 else 3000 if small else 15000,
                          start_balance_mcu=1500000, stop_balance_mcu=1500000-mcu, session_cu_milli=mcu, **session)
            for event, record in [('open_prover_attempt', complete), ('colab_session_settled', settle)]:
                record['egress_event_sha256'] = sha(record)
                ledger_event(g, event, 'leaf-prover', name, family='', artifact_sha256=record['egress_event_sha256'])
                g['run_ledger'][-1]['timestamp_utc'] = record['timestamp_utc']
            g['colab_egress'].extend([intent, complete, settle])
            bindings = []
            if solved:
                bindings.append(dict(model_repo=repo, model_revision_sha=revision, round=0, local_audit_receipt_sha256=sha(a),
                                     egress_event_sha256=complete['egress_event_sha256'], **leaf, **files))
            p['open_prover_models'].append(dict(model_id=repo, model_revision_sha=revision, gpu=model['gpu'],
                effective_dtype=model['effective_dtype'], calls=1, verified_leaves=len(bindings),
                cumulative_cu_milli=mcu, cumulative_cu=mcu/1000, verified_leaf_bindings=bindings))
        p['open_prover_models'].sort(key=lambda m: m['model_id'])
        cls.seal(g)
        return g

    @classmethod
    def quasar(cls):
        g = proof('case3', 'quasar')
        public = {'Solution/Main.lean\x00Solution.Main.quasar': dict(kind='theorem', visibility='public',
                  interface_fingerprint='theorem quasar : True', active_context_fingerprint='""{};"namespace Solution.Main"{}')}
        sources = {s: {k: raw.decode() for k, raw in tree.items()} for s, tree in QUASAR_TREES.items()}
        g.update(metric='paper.AnalyzeSolutionBytes', solution_sources=sources, protected_public_decls_before=public,
                 protected_public_decls_after=deepcopy(public))
        binding = dict(source_run_id=ev.QUASAR_RUN, source_provenance_sha256=sha('archive-envelope'),
                       source_audit_sha256=ev.QUASAR_AUDIT, baseline_audit_sha256=sha('reverified'))
        ledger_event(g, 'import_event', encode(binding).decode(), epoch=0, family='')
        ledger_event(g, 'simplify_launch', 'finder', 'worker', epoch=0)
        g['simplify_receipt'] = dict(schema_version='ar.simplify_receipt.v1', outcome='promoted', attempted=True,
            findings_applied=['fold'], tier1_loc_before=1937, tier1_loc_after=1900, tier2_triggered=True, tier2_passes=2,
            tier2_loc_before=1900, tier2_loc_after=1743, decls_before=30, decls_after=25, anti_golf_pass=True,
            comparator_pass=True, leanchecker_pass=True, sandbox_enforced=True, sorry_count=0, elapsed_ms=300,
            baseline_audit_sha256=sha('reverified'), final_audit_sha256=sha(g['audit_receipt']['receipt']))
        cls.seal(g)
        return g

    @classmethod
    def interrupted(cls, signal, *, gpu='L4', cascade=None):
        run = 'recovered-' + signal.lower()
        session = 'ar-leaf-' + digest(run.encode())[:8] + '-session1'
        # The controller can be terminated during provisioning, before the
        # first intent. Such a session has a cost, not a verified leaf.
        (repo, revision), rate, charge = {'T4': (KIMINA, 1500, 25), 'L4': (TINY, 3000, 50), 'H100': (LARGE, 15000, 250)}[gpu]
        model = dict(model_id=repo, model_revision_sha=revision, gpu=gpu, effective_dtype='uninitialized',
                     calls=0, verified_leaves=0, verified_leaf_bindings=[], cumulative_cu_milli=charge, cumulative_cu=charge/1000)
        settlement = dict(schema_version='ar.colab_egress.v1', run_id=run, epoch=1, session_name=session,
                          allow_colab_prover=True, authorization_source='cli_flag', model_repo=repo,
                          model_revision_sha=revision, gpu=gpu, effective_dtype='uninitialized', phase='session_settled',
                          timestamp_utc=NOW, session_started_utc='2026-12-21T11:59:00Z', session_stopped_utc=NOW,
                          elapsed_sec=60, conservative_rate_mcu_per_hr=rate, start_balance_mcu=1200000,
                          stop_balance_mcu=1200000-charge, session_cu_milli=charge)
        if cascade is not None:
            settlement['gpu_cascade_reason'] = cascade
        settlement['egress_event_sha256'] = sha(settlement)
        p = proof('case2b', 'btn_aro2_ellipsoidal_aarc_duality')['proof_envelope']['provenance']
        p.update(run_id=run, status='interrupted', audit_receipt_sha256='', simplify_receipt_sha256='',
                 colab_egress_sha256=digest(lines([settlement])), open_prover_models=[model])
        g = dict(run_id=run, mode='STANDARD', proof_envelope={'provenance': p}, settlement=settlement,
                 session_name=session, signal=signal, signal_utc='2026-12-21T11:59:30Z', command='colab sessions',
                 before=[session], after=[], recover_exit_code=0, orphan_sessions=0,
                 pipeline_check=dict(mode='live', status='PASS', through_stage=4))
        ledger_event(g, 'contributor_enrolled', 'formalizer', epoch=0)
        ledger_event(g, 'epoch_reserved', 'blueprint_portfolio', family='')
        ledger_event(g, 'colab_session_settled', 'leaf-prover', session, family='',
                     artifact_sha256=settlement['egress_event_sha256'])
        ledger_event(g, 'recovery_interrupted', '', family='')
        cls.seal(g)
        return g

    @classmethod
    def moonshot(cls):
        g = proof('case4', 'aro_multistage_causal_transfer_hierarchy')
        run, p = g['run_id'], g['proof_envelope']['provenance']
        g['mode'] = 'BOUNDED_MOONSHOT'
        p.update(strategist_family='google', contributing_families=['google', 'openai'])
        recovery = {signal: cls.interrupted(signal) for signal in ('SIGTERM', 'SIGKILL')}
        g['colab'] = dict(usage=dict(command='colab usage', exit_code=0, balance_mcu=1750000, active_assignments=0, timestamp_utc=NOW),
                          boundary=[dict(balance_mcu=1375000, tier='tier_8b'), dict(balance_mcu=1375010, tier='tier_32b')], recovery=recovery)
        decl = 'Solution.Vault.transfer.fact'
        helper = audit(ev.MOONSHOT, decl, VAULT.encode(), True, 'Solution/Vault/transfer.lean')
        rec = dict(schema_version='ar.lemma_receipt.v1', expected_type_sha256=sha('obligation'), audit=helper)
        h = digest(VAULT.encode())
        entry = dict(slug='transfer', original_slug='transfer', branch_id='b01', decl=decl, original_sha256=h, source_sha256=h,
                     expected_type_sha256=sha('obligation'), receipt_sha256=sha(rec))
        idx = dict(schema_version='ar.lemma_vault.v1', entries=[entry])
        p['lemma_vault_index_sha256'] = sha(idx)
        loc, probe = ev.lemma_probe(VAULT, decl, (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes())
        g['vault'] = dict(slug='transfer', index=idx, receipt=rec, source=VAULT,
                          probe=dict(loc=loc, probe_sha256=digest(probe.encode()), exit_code=0, sandbox_enforced=True,
                                     tactics_solved={t: False for t in ('rfl', 'simp', 'linarith', 'nlinarith', 'omega', 'decide')}))
        cls.seal(g)
        g['stage7'] = dict(mode='live', status='PASS', through_stage=7)
        build = dict(run_id=run, round=1, build_meta_sha256=sha('build'))
        metrics = digest(b'metrics')
        table = dict(authority='aro_bench_oracle', producer='aro-bench', label='tab:aro-bench', script_sha256=ev.ARO_SCRIPT,
                     metrics_sha256=metrics, optimized_metrics_sha256=metrics)
        c0 = dict(schema_version='ar.contour0_receipt.v1', c0_status='PASS', c0_attempt_sha256=sha('attempt'),
                  secret_redaction_checked=True, pages=[dict(page=1, path='page1.png', sha256=sha('page'))], table_replays=[table], **build)
        contour = dict(receipt=c0, signature=cls.sign('contour0-receipt', c0, version='v3'))
        g['aro_bench'] = dict(contour0=contour, normal_sha256=metrics, optimized_sha256=metrics, table_check_exit_code=0)
        bindings = {k: sha(k) for k in ev.BINDINGS.split()}
        bindings.update(venue_profile='SIAM', audit_receipt_sha256=p['audit_receipt_sha256'], challenge_sha256=ev.MOONSHOT,
                        table_metrics_sha256=metrics, contour0_receipt_sha256=sha(contour), prior_round_receipt_sha256='',
                        prior_rebuttal_delta_sha256='', **build)
        common = dict(executed_contours=[0, 1, 2, 3], unexecuted_contours=[], checkpoint_sha256=sha('checkpoint'), **build)
        receipt = dict(schema_version='ar.round_receipt.v1', prev_round_receipt_sha256='', downgrade_applied_in_round=False,
                       next_action='terminal', **common)
        receipt['signature'] = cls.sign('round-receipt', receipt, version='v3')
        decision = dict(schema_version='ar.pc_decision.v1', sequence=1, outcome='READY_FOR_ARXIV', rejected_at_contour=-1,
                        waivable=False, prev_decision_sha256='', authorizing_waiver_sha256='', round_receipt_sha256=sha(receipt),
                        explorer_html_sha256=sha('explorer'), promoted_sha256={}, **common)
        g['pc'] = dict(decision=decision, round_receipt=receipt, reviews=[])
        for i, (role, family) in enumerate([('formalist', 'anthropic'), ('a_star', 'deepseek'), ('editor', 'anthropic')]):
            r = dict(schema_version='ar.pc_review.v1', role=role, round=1, family=family, model=ev.PC[family],
                     session_id='session' + str(i), bindings=bindings.copy(), verdict='READY_FOR_ARXIV' if i == 1 else 'APPROVE',
                     report_sha256=sha(role), structured_output_sha256=sha(i),
                     structured_output_schema='ar.' + ('statement', 'a_star', 'editor')[i] + '_audit.v1')
            r['signature'] = cls.sign('pc-review', r, key=family, version='v3')
            g['pc']['reviews'].append(r)
            promoted = decision['promoted_sha256']
            promoted[f'c{i+1}_review.json'] = sha(r)
            promoted[('FORMALIST_AUDIT.md', 'REFEREE_AUDIT.md', 'EDITOR_AUDIT.md')[i]] = r['report_sha256']
            promoted[('statement_audit.json', 'a_star_audit.json', 'editor_audit.json')[i]] = r['structured_output_sha256']
        decision['signature'] = cls.sign('pc-decision', decision, version='v3')
        g['export_docx'] = dict(schema_version='ar.export_docx.v1', run_id=run, effective_verdict='READY_FOR_ARXIV',
            decision_sha256=sha(decision), final_round=1, build_meta_sha256=sha('build'), paper_tex_sha256=bindings['paper_tex_sha256'],
            docx_sha256=digest(b'docx'), omml_math_count=1, bib_entry_count=1, cyrillic_source_words=10, cyrillic_preserved_words=9,
            unresolved_refs=0, run_dir_unchanged=True, pandoc_version='pandoc 3.1.3', pandoc_sha256=ev.PANDOC)
        return g

    def measured(self, trees):
        # Reuse real Go measurements only for those exact input bytes. Simulate
        # verified 32B availability for the positive fixture, not for production.
        self.assertEqual(trees, QUASAR_TREES)
        return dict(deepcopy(self.go_observations), boundary=self.manifest['gates']['case4']['colab']['boundary'])

    def replay(self, m, pin=None):
        path = self.tmp / 'manifest.json'
        put(path, m)
        with patch.object(ev, 'head', return_value=REV), patch.object(ev, 'compile_lean'), \
                patch.object(ev, 'measure_go', side_effect=self.measured), redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            return ev.main(['--validate-manifest', str(path), '--clearance-policy', str(self.policy_path),
                            '--evidence-sha256', pin or digest(path.read_bytes())])

    def reject(self, m):
        # Re-pin every mutated vector: a digest mismatch alone is not the tested gate.
        self.assertNotEqual(self.replay(m), 0)

    def changes(self, cases):
        for path, value in cases:
            with self.subTest(path=path, value=value):
                m = deepcopy(self.manifest)
                node = m
                keys = path.split('/')
                for key in keys[:-1]:
                    node = node[int(key) if type(node) is list else key]
                if value is None:
                    del node[keys[-1]]
                else:
                    node[keys[-1]] = value
                self.reject(m)

    def test_full_manifest_recomputed(self):
        m = deepcopy(self.manifest)
        with patch.object(ev, 'compile_lean') as replay, patch.object(ev, 'measure_go', side_effect=self.measured) as measure:
            self.assertIs(ev.validate_manifest(m, REV, self.policy)['passed'], True)
            measure.assert_called_once_with(QUASAR_TREES)
            self.assertEqual(replay.call_count, 3)
            self.assertEqual(replay.call_args.args[3], 'Solution.Vault.transfer.fact')
        self.assertEqual(ev.evaluate(m['gates'], REV, self.policy), m)
        self.assertEqual(self.replay(m), 0)
        self.assertEqual(m['schema_version'], 'ar.v050_acceptance_manifest.v1')
        self.assertEqual(m['engine_version'], '0.5.0')
        self.assertEqual(m['metrics']['verified_32b_calls'], ['call0001'])
        self.assertEqual(m['metrics']['case1']['HARD_PRUNE'], ['F1', 'F2'])
        self.assertEqual(m['metrics']['case1']['SOFT_WARNING'], ['D1'])
        for mode, expected in [('hybrid', 0.80), ('dense', 0.70)]:
            scores = m['metrics']['case1']['semantic'][mode]
            self.assertEqual(scores['Hit@10'], expected)
            self.assertGreater(scores['macro_recall@10'], 0)
        self.assertEqual(m['metrics']['case3']['loc_after'], 1743)

    def test_closed_manifest_stale_mixed_spoofed(self):
        self.changes([('passed', False), ('passed', 1), ('passed', None), ('extra', True),
                      ('schema_version', 'ar.w2_acceptance_manifest.v1'), ('git_head_sha', 'e'*40),
                      ('engine_version', '0.5.0.dev2'), ('gates/extra', {}), ('gates/identity/git_head_sha', 'e'*40),
                      ('gates/identity/policy_sha256', sha('untrusted')), ('gates/case2a/run_id', 'new-case2b'),
                      ('gates/case1/candidate/binary_sha256', sha('another build')),
                      ('gates/case2b/mathlib_semantic/run_id', 'new-case4'), ('metrics/case3/loc_after', 1700)] +
                     [('gates/' + k, None) for k in ev.GATES.split()])
        self.assertNotEqual(self.replay(self.manifest, sha('other')), 0)
        for data in (b'{"passed":false,"passed":true}', b'{"x":NaN}', b'{"g":{"x":1,"x":2}}'):
            self.reject(data)
        for policy in (dict(self.policy, schema_version=2), dict(self.policy, redteam_pubs={})):
            m = deepcopy(self.manifest)
            m['gates']['identity']['policy_sha256'] = sha(policy)
            with self.assertRaises(ValueError):
                ev.validate_manifest(m, REV, policy)

    def test_falsifier_and_semantic_gates(self):
        self.changes([('gates/case1/' + path, val) for path, val in [
            ('baseline/commit', REV), ('screens/U4', None), ('screens/T1/baseline', None),
            ('screens/T1/candidate/screen/verdict', 'falsified'), ('screens/D1/candidate/warnings', []),
            ('screens/F1/candidate/kernel_replay_receipt/verifier_receipt/comparator_pass', False),
            ('screens/F1/candidate/kernel_replay_receipt/source_sha256', sha('unbound')),
            ('screens/D1/candidate/warnings/0/defect_class', 'general_numeric_violation'),
            ('restart_parity/nodes_with_warning/b', 'pruned'), ('restart_parity/pruned_with_warning', 1),
            ('semantic/dense/Q01', None), ('semantic/hybrid/Q02/found', []), ('semantic/dense/Q01/recall', 1),
            ('fixtures_sha256/w1_falsifier_20.json', '973f8a9a'), ('semantic/hybrid/Q01/top10/2/name', 'Other.decl0')]])
        for mode in ('hybrid', 'dense'):
            m = deepcopy(self.manifest)
            q = m['gates']['case1']['semantic'][mode]['Q01']
            q['top10'][0]['name'] = 'Miss'
            q.update(found=[], recall=0.0)
            self.reject(m)
        m = deepcopy(self.manifest)
        for key in ('T1', 'F5'):
            s = m['gates']['case1']['screens'][key]['candidate']['screen']
            s.update(verdict='inconclusive_unsupported', solver_backend='', ir_sha256='')
        self.reject(m)

    def test_refutation_rejects_spaced_lean_exit_after_rebinding(self):
        g = deepcopy(self.manifest['gates']['case1'])
        candidate = g['screens']['F1']['candidate']
        receipt = candidate['kernel_replay_receipt']
        receipt['solution_source'] += '#  exit\n'
        data = receipt['solution_source'].encode()
        receipt['source_sha256'] = digest(data)
        receipt['verifier_receipt']['solution_files'][0].update(sha256=digest(data), loc=len(data.splitlines()))
        candidate['screen']['kernel_replay_sha256'] = sha(receipt)
        with self.assertRaisesRegex(ValueError, 'early Lean termination'):
            ev.case1(g, REV)

    def test_btn_walls_and_parent(self):
        self.changes([('gates/case2a/warm_solve_ms', 1442001), ('gates/case2a/cold_provision_ms', None),
                      ('gates/case2a/baseline_audit_sha256', 'f635a763'), ('gates/case2b/mathlib_semantic/exit_code', 1),
                      ('gates/case2b/pipeline_check/report/mode', 'archival'), ('gates/case2b/pipeline_check/report/through_stage', 4),
                      ('gates/case2b/pipeline_check/report/status', 'FAIL'), ('gates/case2b/audit_receipt/passed', False),
                      ('gates/case2b/committed_branch/strategy_summary', 'substituted'),
                      ('gates/case2b/critic_reviews/1_l01_r0.json/signature', 'invalid')])
        for change in (dict(axioms=['untrusted']), dict(status='rejected'), dict(sorry_count=1),
                       dict(leanchecker_pass=False), dict(challenge_sha256=ev.BTN), dict(resolved_goal_decl='Challenge.other')):
            with self.subTest(change=change):
                m = deepcopy(self.manifest)
                g = m['gates']['case2b']
                g['audit_receipt']['receipt'].update(change)
                self.seal(g)
                self.reject(m)

    def test_signed_index_and_observed_semantic_query(self):
        self.changes([('gates/case2b/' + path, value) for path, value in [
            ('mathlib_semantic/query', 'substitution'), ('mathlib_semantic/results/0/name', 'stale'),
            ('mathlib_semantic/result_count', 2), ('mathlib_semantic/hybrid', 1),
            ('semantic_index/signature', 'untrusted'), ('semantic_index/receipt/row_count', 1)]])
        for key in ('manifest_sha256', 'mathlib_rev', 'embed_model_sha256'):
            m = deepcopy(self.manifest)
            g = m['gates']['case2b']
            env = g['semantic_index']
            env['receipt'][key] = sha('stale')[:len(env['receipt'][key])]
            env['signature'] = self.sign('semantic-index', env)
            g['mathlib_semantic']['receipt_sha256'] = m['gates']['case1']['semantic_receipt_sha256'] = sha(env)
            self.reject(m)

    def test_resigned_leaf_requires_a_verified_declaration_not_just_a_file(self):
        for change in [dict(name='other', lean_decl_id='other'), dict(status='superseded'), dict(kind='def'),
                       dict(sorry_count=1), dict(live_source_path='04_proof/.branches/b02/Solution/Main.lean')]:
            with self.subTest(change=change):
                m = deepcopy(self.manifest)
                g = m['gates']['case2b']
                g['proof_graph']['nodes'][0].update(change)
                self.seal(g)
                self.reject(m)
        for change in [dict(sorry_before=2, sorry_after=1), dict(verified_utc='2026-12-21T11:00:00Z'),
                       dict(node_id='b02:other')]:
            with self.subTest(change=change):
                m = deepcopy(self.manifest)
                g = m['gates']['case2b']
                receipt, = g['leaf_audits'].values()
                receipt.update(change)
                g['leaf_audits'] = {sha(receipt) + '.json': receipt}
                intent, complete, _ = g['colab_egress']
                binding, = g['proof_envelope']['provenance']['open_prover_models'][0]['verified_leaf_bindings']
                intent['node_id'] = complete['node_id'] = binding['node_id'] = receipt['node_id']
                complete['local_audit_receipt_sha256'] = binding['local_audit_receipt_sha256'] = sha(receipt)
                complete.pop('egress_event_sha256')
                h = sha(complete)
                g['run_ledger'][-2]['artifact_sha256'] = complete['egress_event_sha256'] = binding['egress_event_sha256'] = h
                self.seal(g)
                self.reject(m)

    def test_credit_requires_reachable_leaf_and_pre_lean_critic(self):
        for case in ('unused', 'cycle', 'historical', 'duplicate_target', 'late_critic', 'early_intent'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                g = m['gates']['case2b']
                nodes = g['proof_graph']['nodes']
                leaf, target = nodes
                if case == 'unused':
                    target['deps'] = []
                elif case == 'cycle':
                    leaf['deps'] = [target['id']]
                elif case == 'historical':
                    nodes.append(dict(leaf, id='old', file='', status='superseded', live_source_path='',
                                      source_sha256='', start=0, end=0, deps=[leaf['id']]))
                    target['deps'] = ['old']
                elif case == 'duplicate_target':
                    other = dict(target, id='other', file='Solution/Other.lean', live_source_path='04_proof/Solution/Other.lean')
                    nodes.append(other)
                    g['audit_receipt']['receipt']['solution_files'].append(dict(path=other['file'], sha256=other['source_sha256'], loc=4))
                elif case == 'late_critic':
                    ledger = g['run_ledger']
                    ledger.append(ledger.pop(4))
                elif case == 'early_intent':
                    g['colab_egress'][0]['timestamp_utc'] = '2026-12-21T11:59:40Z'
                self.seal(g)
                self.reject(m)
        m = deepcopy(self.manifest)
        g = m['gates']['case2b']
        leaf, target = g['proof_graph']['nodes']
        bridge = dict(leaf, id='bridge', name='bridge', lean_decl_id='bridge', kind='def', deps=[leaf['id']])
        target['deps'] = [bridge['id']]
        g['proof_graph']['nodes'] = [target, bridge, leaf]
        self.seal(g)
        self.assertEqual(self.replay(m), 0)

    def test_duplicate_critic_artifact_commitment(self):
        m = deepcopy(self.manifest)
        g = m['gates']['case2b']
        ledger = g['run_ledger']
        # A different retired tab makes both events independently ledger-valid.
        # Insert it first so a last-wins artifact map would hide the duplicate.
        index = next(i for i, e in enumerate(ledger) if e['event'] == 'critic_reviewed')
        tab = ledger[index]['controller_tab_id']
        ledger[index:index] = [dict(e, controller_tab_id='critic2') for e in ledger if e['controller_tab_id'] == tab]
        self.seal(g)
        pub = ev.trust(self.policy)
        ev.w2.ledger(ledger, g['proof_envelope']['provenance'], pub)
        with self.assertRaisesRegex(ValueError, 'duplicate critic commitment'):
            ev.evaluate(m['gates'], REV, self.policy)

    def test_shared_wave2_acyclic_publication_vector(self):
        # Same public test seed, timestamps and omitted-zero wire as
        # internal/proof/{schemas,commit,leaf_prover}_test.go. This 8B
        # interoperability vector never substitutes for the 32B release gate.
        put(self.tmp / 'zero.der', bytes.fromhex('302e020100300506032b657004220420') + bytes(32))
        self.openssl('pkey', '-inform', 'DER', '-in', 'zero.der', '-out', 'vector')
        pub = self.openssl('pkey', '-in', 'vector', '-pubout', '-outform', 'DER')[-32:]
        now = '2026-12-01T12:00:00Z'
        name = 'ar-leaf-run00001-call0001'
        model = dict(model_repo=TINY[0], model_revision_sha=TINY[1], gpu='L4', effective_dtype='fp8_per_tensor')
        leaf = dict(call_id='call0001', branch_id='b01', node_id='leaf', node_revision=1,
                    leaf_decl='Solution.Main.t0', goal_sha256=digest(b'True'))
        session = dict(schema_version='ar.colab_egress.v1', run_id='run', epoch=1, session_name=name,
                       allow_colab_prover=True, authorization_source='intake_opt_in', **model)
        intent = dict(phase='intent', sanitized_ok=True, prompt_sha256=digest(b'{}'), worker_script_sha256=digest(b'print(0)\n'),
                      timestamp_utc='2026-12-01T11:59:40Z', **leaf, **session)
        a = dict(schema_version='ar.leaf_audit_receipt.v1', run_id='run', round=0, candidate_index=0,
                 candidate_sha256=digest(b'trivial'), assembled_file='Solution/Main.lean',
                 assembled_file_sha256=digest(b'theorem t0 : True := trivial -- 1\n'), sorry_before=1, sorry_after=0,
                 isolated_passed=True, assembled_passed=True, axioms=[], verified_utc=now, **leaf, **model)
        self.assertEqual(ev.sha(a), '81eab8d206675e57f15f778c5ea620491ccd4494914011ebf56c542d5825b100')
        complete = dict(intent, phase='complete', candidates_returned=16, candidates_attempted_compile=1,
                        candidates_verified=1, selected_candidate_index=0, local_audit_receipt_sha256=sha(a),
                        timestamp_utc=now, elapsed_ms=20000)
        settled = dict(phase='session_settled', session_started_utc='2026-12-01T11:59:00Z',
                       session_stopped_utc='2026-12-01T12:00:00.000000001Z', elapsed_sec=61,
                       conservative_rate_mcu_per_hr=3000, start_balance_mcu=100000, stop_balance_mcu=99980,
                       session_cu_milli=51, timestamp_utc='2026-12-01T12:00:01Z', **session)
        complete['egress_event_sha256'] = sha(complete)
        settled['egress_event_sha256'] = sha(settled)
        self.assertEqual(ev.w2.event_digest(complete), '1fdde069068c397685e2b32cc604d7f9668253b4dc5e91f92a91e6b816facd1e')
        self.assertEqual(ev.w2.event_digest(settled), '3717577860b64de36747eb91243b3c8b856945aa2e7134c71b0d95f44fdfa983')
        self.assertEqual(ev.w2.settlement(settled), 51)
        self.assertEqual(digest(lines([intent, complete, settled])), 'd2b218a6bc2d8c16b00b58c4bb13cc3b47a9670e1e4942d842c9173e557b3efc')
        binding = ev.w2.verified_leaf(complete, {sha(a) + '.json': a})
        self.assertEqual(ev.sha(binding), '1b312987b3613992bfb7153795fd14e546b21ade9eb3113e14361ae1db3c6e37')
        g = dict(run_id='run')
        ledger_event(g, 'contributor_enrolled', 'formalizer', epoch=0)
        ledger_event(g, 'epoch_reserved', 'blueprint_portfolio', family='')
        for event, record in [('open_prover_attempt', complete), ('colab_session_settled', settled)]:
            ledger_event(g, event, 'leaf-prover', name, family='', artifact_sha256=record['egress_event_sha256'])
        prev = ''
        for seq, e in enumerate(g['run_ledger'], 1):
            e.update(seq=seq, prev_entry_sha256=prev, timestamp_utc=now if seq < 4 else settled['timestamp_utc'])
            e['signature'] = self.sign('run-ledger', e, key='vector')
            ev.w2.ledger_entry(e, pub)
            prev = sha(e)
        self.assertEqual(sha(g['run_ledger'][2]), '24ac99415ee4d757c17ebdee481381a6ace83cf41b8db0a6cdb25d4394e02e06')
        self.assertEqual(prev, 'fba68e320748ae84e9763d51763f21e5ab8f62a47ed2692f532ddc47477d0e56')

    def test_only_32b_winning_leaf_counts(self):
        for attempts in [((KIMINA, True),), ((TINY, True),), ((LARGE, False), (TINY, True)), ((LARGE, False),)]:
            with self.subTest(attempts=attempts):
                m = deepcopy(self.manifest)
                m['gates']['case2b'] = self.leaf(attempts)
                with self.assertRaisesRegex(ValueError, 'no pinned 32B leaf'):
                    ev.evaluate(m['gates'], REV, self.policy)
                self.reject(m)
        m = deepcopy(self.manifest)
        for other in (TINY, KIMINA):
            m['gates']['case2b'] = self.leaf(((LARGE, True), (other, False)))
            self.assertEqual(self.replay(m), 0)

    def test_worker_pin_pairs_and_settlement_wire(self):
        for kind in ('legacy', 'mixed', 'settlement', 't4_legacy', 't4_reason'):
            with self.subTest(kind=kind):
                m = deepcopy(self.manifest)
                g = self.leaf(((LARGE, True), (KIMINA, False)))
                m['gates']['case2b'] = g
                i = 3 if kind.startswith('t4_') else 0
                intent, complete, settled = g['colab_egress'][i:i+3]
                if kind == 'settlement':
                    settled['worker_script_sha256'] = ev.w2.WORKER_SHA
                elif kind == 't4_reason':
                    for row in (intent, complete, settled):
                        row.pop('gpu_cascade_reason')
                else:
                    intent['worker_script_sha256'] = ev.w2.LEGACY_W2_WORKER_SHA
                    if kind != 'mixed':
                        complete['worker_script_sha256'] = ev.w2.LEGACY_W2_WORKER_SHA
                for row in (complete, settled):
                    old = row['egress_event_sha256']
                    row['egress_event_sha256'] = ev.w2.event_digest(row)
                    for entry in g['run_ledger']:
                        if entry.get('artifact_sha256') == old:
                            entry['artifact_sha256'] = row['egress_event_sha256']
                    for model in g['proof_envelope']['provenance']['open_prover_models']:
                        for binding in model['verified_leaf_bindings']:
                            if binding['egress_event_sha256'] == old:
                                binding['egress_event_sha256'] = row['egress_event_sha256']
                self.seal(g)
                if kind == 'legacy':
                    self.assertEqual(self.replay(m), 0)
                else:
                    self.reject(m)

    def test_authenticated_leaf_joins_after_resigning(self):
        for case in ('no_bindings', 'empty_bindings', 'bad_binding', 'ledger_attempt', 'ledger_settlement', 'tab', 'epoch',
                     'event_digest', 'missing_settlement', 'duplicate_event', 'wrong_cu', 'no_charge', 'missing_audit',
                     'noncanonical_audit', 'mixed_run', 'parent_stopped', 'unverified_parent', 'not_winner', 'duplicate_binding'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                g = m['gates']['case2b']
                p = g['proof_envelope']['provenance']
                model, = p['open_prover_models']
                binding, = model['verified_leaf_bindings']
                log = g['colab_egress']
                _, complete, settle = log
                attempt, settlement = g['run_ledger'][-2:]
                if case == 'no_bindings':
                    model.pop('verified_leaf_bindings')
                elif case == 'empty_bindings':
                    model.update(verified_leaf_bindings=[], verified_leaves=0)
                elif case == 'bad_binding':
                    binding['goal_sha256'] = sha('stale')
                elif case == 'ledger_attempt':
                    attempt['artifact_sha256'] = sha('wrong')
                elif case == 'ledger_settlement':
                    settlement['artifact_sha256'] = sha('wrong')
                elif case == 'tab':
                    settlement['controller_tab_id'] = 'ar-leaf-xxxxxxxx-xxxxxxxx'
                elif case == 'epoch':
                    attempt['epoch'] = 2
                elif case == 'event_digest':
                    # A digest that includes the old self-reference is not EventDigest().
                    complete['egress_event_sha256'] = attempt['artifact_sha256'] = binding['egress_event_sha256'] = sha(complete)
                elif case == 'missing_settlement':
                    log.pop()
                    g['run_ledger'].pop()
                elif case == 'duplicate_event':
                    log.append(deepcopy(complete))
                elif case == 'wrong_cu':
                    model.update(cumulative_cu_milli=251, cumulative_cu=0.251)
                elif case == 'no_charge':
                    settle.pop('egress_event_sha256')
                    settle['session_cu_milli'] = 0
                    settlement['artifact_sha256'] = settle['egress_event_sha256'] = sha(settle)
                elif case == 'missing_audit':
                    g['leaf_audits'].clear()
                elif case == 'noncanonical_audit':
                    next(iter(g['leaf_audits'].values()))['candidate_index'] = 3
                elif case == 'mixed_run':
                    complete['run_id'] = 'new-case2a'
                elif case == 'parent_stopped':
                    p.update(status='budget_exhausted', barrier_report_sha256=sha('barrier'))
                elif case == 'unverified_parent':
                    p['authoritative'] = False
                elif case == 'not_winner':
                    g['audit_receipt']['receipt']['solution_files'][0]['sha256'] = sha('other branch')
                elif case == 'duplicate_binding':
                    model['verified_leaf_bindings'].append(deepcopy(binding))
                self.seal(g)
                self.reject(m)

    def test_quasar_integer_floor_zero_drift_and_import(self):
        for key, value in [('protected_public_decls_after', {}), ('metric', 'wc -l'),
                           ('simplify_receipt/anti_golf_pass', False), ('simplify_receipt/tier1_loc_before', 1936)]:
            self.changes([('gates/case3/' + key, value)])
        m = deepcopy(self.manifest)
        g = m['gates']['case3']
        g['audit_receipt']['receipt']['solution_files'][0]['loc'] = 1744
        g['simplify_receipt'].update(tier2_loc_after=1744, final_audit_sha256=sha(g['audit_receipt']['receipt']))
        self.seal(g)
        with self.assertRaisesRegex(ValueError, 'insufficient net LOC'):
            ev.evaluate(m['gates'], REV, self.policy)
        self.reject(m)
        m = deepcopy(self.manifest)
        next(iter(m['gates']['case3']['protected_public_decls_after'].values()))['interface_fingerprint'] = 'drift'
        self.reject(m)

    def test_quasar_signed_v2_import_and_reimport(self):
        for case in ('portfolio', 'reimport', 'signature', 'digest', 'noncanonical', 'wrong_run', 'wrong_audit',
                     'wrong_challenge', 'contributors', 'missing_source', 'missing_models', 'changed_models',
                     'duplicate_model', 'bad_leaf', 'duplicate_receipt'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                g = m['gates']['case3']
                archive = ev.universal(m['gates']['universal'], REV)[ev.QUASAR_RUN]
                imported = g['proof_envelope']['provenance']
                source = deepcopy(m['gates']['case2b']['proof_envelope']['provenance'])
                source.update(run_id=ev.QUASAR_RUN, challenge_sha256=ev.QUASAR, audit_receipt_sha256=ev.QUASAR_AUDIT,
                              engine_version='0.5.0.dev2')
                models = source['open_prover_models']
                model, = models
                if case == 'reimport':
                    source.update(stage_4_mode='imported_verified', inherited_open_prover_models=source.pop('open_prover_models'))
                    source.pop('critic_reviews_sha256')
                    source.pop('colab_egress_sha256')
                elif case == 'wrong_run':
                    source['run_id'] = 'wrong-source'
                elif case == 'wrong_audit':
                    source['audit_receipt_sha256'] = sha('other')
                elif case == 'wrong_challenge':
                    source['challenge_sha256'] = ev.BTN
                elif case == 'contributors':
                    source['contributing_families'] = ['openai', 'google']
                elif case == 'duplicate_model':
                    models.append(deepcopy(model))
                elif case == 'bad_leaf':
                    model['verified_leaf_bindings'][0]['round'] = 4
                elif case == 'duplicate_receipt':
                    model.update(calls=2, verified_leaves=2)
                    leaves = model['verified_leaf_bindings']
                    leaves.append(dict(leaves[0], call_id='call0002', egress_event_sha256=sha('second')))
                env = dict(provenance=source, signature=self.sign('proof-meta', source))
                if case == 'signature':
                    source['run_meta_sha256'] = sha('tampered after signing')
                raw = encode(env) + (b'\n' if case == 'noncanonical' else b'')
                event = g['run_ledger'][0]
                binding = json.loads(event['role'])
                if case != 'missing_source':
                    binding['source_provenance_json'] = raw.decode()
                pin = sha('wrong digest') if case == 'digest' else sha(env)
                binding['source_provenance_sha256'] = archive['proof_envelope_sha256'] = pin
                event['role'] = encode(binding).decode()
                if case != 'missing_models':
                    imported['inherited_open_prover_models'] = deepcopy(models)
                if case == 'changed_models':
                    imported['inherited_open_prover_models'][0]['calls'] += 1
                # Re-sign everything outside the source to test the nested proof, not a stale ledger.
                self.seal(g)
                if case in ('portfolio', 'reimport'):
                    self.assertEqual(self.replay(m), 0)
                else:
                    self.reject(m)

    def test_blueprint_rejects_inherited_or_unpaired_models(self):
        local = self.manifest['gates']['case2b']['proof_envelope']['provenance']
        models, egress = local['open_prover_models'], local['colab_egress_sha256']
        for fields, error in [
            (dict(inherited_open_prover_models=models), 'missing or unexpected field'),
            (dict(open_prover_models=models), 'unpaired open prover attribution'),
            (dict(colab_egress_sha256=egress), 'unpaired open prover attribution'),
            (dict(open_prover_models=[], colab_egress_sha256=egress), 'unpaired open prover attribution'),
            (dict(open_prover_models=[]), 'missing evidence rows'),
            (dict(open_prover_models=models, colab_egress_sha256=''), 'invalid digest'),
        ]:
            with self.subTest(fields=fields.keys(), error=error):
                m = deepcopy(self.manifest)
                g = m['gates']['case4']
                g['proof_envelope']['provenance'].update(fields)
                self.seal(g)
                with self.assertRaisesRegex(ValueError, error):
                    ev.provenance(g, ev.trust(self.policy), 'proved')
                with self.assertRaisesRegex(ValueError, error):
                    ev.validate_manifest(m, REV, self.policy)

    def test_local_and_imported_attribution_order(self):
        leaf = self.leaf(((LARGE, True), (TINY, False)))
        models = leaf['proof_envelope']['provenance']['open_prover_models']
        pub = ev.trust(self.policy)
        for g, field in ((leaf, 'open_prover_models'), (self.quasar(), 'inherited_open_prover_models')):
            with self.subTest(field=field):
                p = g['proof_envelope']['provenance']
                p[field] = models
                self.seal(g)
                self.assertEqual(ev.provenance(g, pub, 'proved'), p)
                p[field] = models[::-1]
                self.seal(g)
                with self.assertRaisesRegex(ValueError, 'duplicate or unsorted attribution'):
                    ev.provenance(g, pub, 'proved')
                p[field] = []
                self.seal(g)
                with self.assertRaises(ValueError):
                    ev.provenance(g, pub, 'proved')

    def test_quasar_legacy_attestation_is_the_archive_pin(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            args = SimpleNamespace(evidence_dir=root, runs_dir=root / 'runs', archive_manifest=root / 'archive-manifest.json',
                                   binary='candidate', clearance_policy=self.policy_path)
            put(args.archive_manifest, {})
            run = args.runs_dir / ev.QUASAR_RUN
            put(run / '04_proof/.run_mutation.lock', b'')
            files = QUASAR_TREES['before']
            for path, data in files.items():
                put(run / '04_proof' / path, data)
            receipt = audit(ev.QUASAR, 'quasar')
            receipt['solution_files'] = [dict(path=k, loc=len(v.splitlines()), sha256=digest(v)) for k, v in files.items()]
            put(run / '05_verify/audit-receipt.json', receipt)
            attestation = dict(schema_version='ar.legacy_run_attestation.v1', run_id=ev.QUASAR_RUN,
                               challenge_sha256=ev.QUASAR, audit_receipt_sha256=sha(receipt), run_meta_sha256=sha('meta'),
                               guard_state_sha256=sha('guard'), source_solution_sha256=sha({k: digest(v) for k, v in files.items()}),
                               source_prover_family='openai', source_contributing_families=['openai'], source_authoritative=True,
                               legacy_engine_version='0.3.0')
            legacy = root / 'legacy' / (ev.QUASAR_RUN + '.json')
            put(legacy, dict(attestation=attestation, signature=self.sign('legacy-run', attestation, 'owner')))
            # Historical intake and the archival CLI are external. Exercise the actual
            # file selection, audit inventory and signed import commitment here.
            with patch.object(ev, 'QUASAR_AUDIT', sha(receipt)), patch.object(ev, 'ARCHIVES', {ev.QUASAR_RUN: (6, ev.QUASAR)}), \
                    patch.object(ev, 'intake'), patch.object(ev, 'command', return_value=encode(ev.report(6, 'archival'))) as cli:
                baseline, = ev.archives(args)
                self.assertEqual(cli.call_args.args[-2:], ('--legacy-attestation', legacy))
                g = self.quasar()
                event = g['run_ledger'][0]
                binding = json.loads(event['role'])
                self.assertNotIn('source_provenance_json', binding)
                pub = ev.trust(self.policy)
                binding['source_provenance_sha256'] = digest(legacy.read_bytes())
                event['role'] = encode(binding).decode()
                self.seal(g)
                self.assertEqual(ev.quasar(g, pub, baseline)['loc_after'], 1743)
                put(legacy, legacy.read_bytes() + b'\n')
                changed, = ev.archives(args)
                with self.assertRaisesRegex(ValueError, 'evidence mismatch'):
                    ev.quasar(g, pub, changed)
                event['role'] = encode(dict(binding, source_provenance_sha256=sha('wrong source'))).decode()
                self.seal(g)
                with self.assertRaisesRegex(ValueError, 'evidence mismatch'):
                    ev.quasar(g, pub, baseline)

    def test_quasar_replay_recomputes_instead_of_comparing_two_claims(self):
        for case in ('fake_fingerprints', 'wrong_count', 'extra_file', 'source_drift'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                g = m['gates']['case3']
                if case == 'fake_fingerprints':
                    for side in ('before', 'after'):
                        next(iter(g['protected_public_decls_' + side].values()))['interface_fingerprint'] = 'fabricated'
                elif case == 'wrong_count':
                    g['simplify_receipt']['decls_before'] = 999
                    self.seal(g)
                elif case == 'extra_file':
                    g['solution_sources']['before']['Solution/Extra.lean'] = 'theorem extra : True := by trivial'
                elif case == 'source_drift':
                    g['solution_sources']['after']['Solution/Main.lean'] += ' '
                self.reject(m)

    def test_moonshot_vault_cu_paper_and_export(self):
        self.changes([('gates/case4/' + path, value) for path, value in [
            ('mode', 'STANDARD'), ('vault/probe/loc', 7), ('vault/probe/tactics_solved/simp', True),
            ('vault/probe/tactics_solved/omega', None), ('vault/receipt/audit/sorry_count', 1), ('vault/source', 'trivial'),
            ('colab/boundary/1/tier', 'tier_8b'), ('colab/usage/exit_code', 1), ('colab/recovery/SIGTERM', None),
            ('colab/recovery/SIGKILL/after', ['orphan']), ('colab/recovery/SIGKILL/orphan_sessions', 1),
            ('pc/reviews/1/session_id', 'session0'), ('pc/round_receipt/signature', 'invalid'),
            ('pc/reviews/0/bindings/run_id', 'other'), ('stage7/status', 'FAIL'), ('aro_bench/table_check_exit_code', 1),
            ('aro_bench/optimized_sha256', sha('drift')), ('export_docx/run_dir_unchanged', False),
            ('export_docx/omml_math_count', 0), ('export_docx/bib_entry_count', 0), ('export_docx/unresolved_refs', 1),
            ('export_docx/cyrillic_preserved_words', 8), ('export_docx/cyrillic_source_words', 0),
            ('export_docx/run_id', 'another'), ('export_docx/pandoc_sha256', sha('fake'))]])
        for family, model in [('google', 'gemini-4-neon'), ('openai', 'gpt-6.3-astra'), ('deepseek', 'deepseek-v4.1-flash')]:
            with self.subTest(family=family):
                m = deepcopy(self.manifest)
                r = m['gates']['case4']['pc']['reviews'][0]
                r.update(family=family, model=model)
                r['signature'] = self.sign('pc-review', r, family, 'v3')
                decision = m['gates']['case4']['pc']['decision']
                decision['promoted_sha256']['c1_review.json'] = sha(r)
                decision['signature'] = self.sign('pc-decision', decision, version='v3')
                m['gates']['case4']['export_docx']['decision_sha256'] = sha(decision)
                self.reject(m)

    def test_signal_recovery_needs_a_signed_settlement_and_terminal(self):
        self.changes([('gates/case4/colab/recovery/SIGKILL/' + field, value) for field, value in [
            ('run_id', 'new-case2b'), ('signal_utc', '2026-12-21T11:58:00Z'), ('proof_envelope', None),
            ('settlement/session_cu_milli', 100), ('run_ledger', []), ('pipeline_check/through_stage', 3)]])
        for case in ('wrong_digest', 'wrong_tab', 'wrong_epoch', 'no_terminal', 'reused_run', 'unbilled', 'not_interrupted'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                recovery = m['gates']['case4']['colab']['recovery']
                r = recovery['SIGKILL']
                entry, terminal = r['run_ledger'][-2:]
                p = r['proof_envelope']['provenance']
                if case == 'wrong_digest':
                    entry['artifact_sha256'] = sha('unrelated')
                elif case == 'wrong_tab':
                    entry['controller_tab_id'] = recovery['SIGTERM']['session_name']
                elif case == 'wrong_epoch':
                    entry['epoch'] = 2
                elif case == 'no_terminal':
                    terminal['event'] = 'simplify_rollback'
                elif case == 'reused_run':
                    recovery['SIGTERM'] = dict(deepcopy(r), signal='SIGTERM')
                elif case == 'unbilled':
                    p['open_prover_models'][0].update(cumulative_cu_milli=49, cumulative_cu=0.049)
                elif case == 'not_interrupted':
                    p['status'] = 'proved'
                self.seal(r)
                self.reject(m)

    def test_recovery_gpu_cascade_reason(self):
        pub, observed = ev.trust(self.policy), ev.stamp(NOW)
        for gpu, reason in [('T4', 'tier_8b_capacity_503'), ('L4', 'tier_32b_capacity_503'), ('L4', 'tier_32b_unverified_preflight'), ('H100', None)]:
            with self.subTest(gpu=gpu, reason=reason):
                ev.recovery(self.interrupted('SIGKILL', gpu=gpu, cascade=reason), 'SIGKILL', pub, observed)
        for gpu, reason in [('L4', ''), ('L4', 'unknown'), ('H100', 'tier_32b_capacity_503')]:
            with self.subTest(gpu=gpu, reason=reason), self.assertRaisesRegex(ValueError, 'invalid GPU cascade'):
                ev.recovery(self.interrupted('SIGKILL', gpu=gpu, cascade=reason), 'SIGKILL', pub, observed)

        for reason in (None, '', 'tier_32b_capacity_503'):
            with self.assertRaises(ValueError):
                ev.recovery(self.interrupted('SIGTERM', gpu='T4', cascade=reason), 'SIGTERM', pub, observed)
        for field, value in [('before', []), ('worker_script_sha256', ev.w2.WORKER_SHA)]:
            g = self.interrupted('SIGTERM', gpu='T4', cascade='tier_8b_capacity_503')
            if field == 'before':
                g[field] = value
            else:
                row = g['settlement']
                row[field] = value
                row['egress_event_sha256'] = ev.w2.event_digest(row)
                g['run_ledger'][-2]['artifact_sha256'] = row['egress_event_sha256']
                g['proof_envelope']['provenance']['colab_egress_sha256'] = digest(lines([row]))
                self.seal(g)
            with self.assertRaises(ValueError):
                ev.recovery(g, 'SIGTERM', pub, observed)

    def test_vault_kernel_replay_is_mandatory_even_with_all_green_claims(self):
        m = deepcopy(self.manifest)
        g = m['gates']['case4']
        v = g['vault']
        # A valid long statement with an immediate rfl proof. Recommit the
        # source, receipt, index and probe to exercise the actual replay gate.
        source = '''import Challenge
namespace Solution.Vault.transfer
theorem fact
    (T : ℕ)
    (π : (Fin T → ℝ) → Fin T → ℝ)
    (h : Challenge.IsStatic T π) :
    π = π := by
  have h1 : π = π := rfl
  have h2 : π = π := h1
  exact h2
end Solution.Vault.transfer
'''
        decl = v['receipt']['audit']['target_decl']
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        loc, probe = ev.lemma_probe(source, decl, challenge)
        self.assertGreaterEqual(loc, 8)
        v['source'] = source
        v['probe'].update(loc=loc, probe_sha256=digest(probe.encode()))
        h = digest(source.encode())
        v['receipt']['audit']['solution_files'][0].update(sha256=h, loc=len(source.splitlines()))
        v['index']['entries'][0].update(source_sha256=h, original_sha256=h, receipt_sha256=sha(v['receipt']))
        g['proof_envelope']['provenance']['lemma_vault_index_sha256'] = sha(v['index'])
        self.seal(g)
        with patch.object(ev, 'compile_lean', side_effect=[None, None, ValueError('rfl solved')]) as lean:
            with self.assertRaisesRegex(ValueError, 'rfl solved'):
                ev.validate_manifest(m, REV, self.policy)
            self.assertEqual(lean.call_args.args[1], probe)

    def test_vault_comments_do_not_pad_or_supply_challenge_references(self):
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        decl = 'Solution.Vault.transfer.fact'
        loc, probe = ev.lemma_probe(VAULT, decl, challenge)
        self.assertEqual(loc, 8)
        for tactic in ev.TACTICS:
            self.assertIn(f'fail_if_success (solve | {tactic})', probe)
        # Identical import, namespace and theorem header to the eight-line positive above.
        padded = VAULT.replace('  have left : π a = u := hu a\n', '-- filler\n' * 10).replace('left.trans', '(hu a).trans')
        with self.assertRaisesRegex(ValueError, 'trivial or unsupported Vault lemma'):
            ev.lemma_probe(padded, decl, challenge)
        for early_exit in ('#exit', '#  exit'):
            with self.assertRaisesRegex(ValueError, 'early Lean termination'):
                ev.lemma_probe(early_exit + '\n' + VAULT, decl, challenge)
        with self.assertRaisesRegex(ValueError, 'no frozen Challenge'):
            ev.lemma_probe(VAULT.replace('Challenge.', 'Other.') + '-- Challenge.IsStatic\n', decl, challenge)

    def test_vault_requires_real_import_and_rejects_local_challenge(self):
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        decl = 'Solution.Vault.transfer.fact'
        spoof = 'namespace Challenge\ndef IsStatic : Prop := True\nend Challenge\n'
        for header in (spoof, '-- import Challenge\n', '/- import Challenge -/\n', 'def decoy := "import Challenge"\n',
                       'section\nimport Challenge\nend\n', 'import Challenge.Extra\n', 'import Challenge\n' + spoof,
                       'import Challenge\ndef Challenge.IsStatic : Prop := True\n',
                       'import Challenge\nprivate abbrev _root_.Challenge.BoxDist := True\n'):
            with self.subTest(header=header), self.assertRaisesRegex(ValueError, 'import Challenge|local Challenge'):
                ev.lemma_probe(VAULT.replace('import Challenge\n', header), decl, challenge)

    def test_vault_resolves_only_visible_challenge_symbols_after_the_name(self):
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        decl = 'Solution.Vault.transfer.fact'
        head = 'import Challenge\nnamespace Solution.Vault.transfer\n'
        proof_body = ''.join(f'  have h{i} : True := trivial\n' for i in range(6)) + '  exact h5\nend Solution.Vault.transfer\n'
        cases = [
            ('open Challenge', 'IsStatic', ': True'),
            ('open Challenge', 'fact', '(BoxDist : ℝ) : BoxDist = BoxDist'),
            ('open Challenge', 'fact', '{a BoxDist : ℝ} : a = BoxDist'),
            ('open Challenge', 'fact', '[BoxDist : Inhabited ℝ] : True'),
            ('open Challenge\ndef BoxDist : Prop := True', 'fact', ': BoxDist'),
            ('open Challenge\nlemma BoxDist : True := trivial', 'fact', ': BoxDist = BoxDist'),
            ('open Challenge\nvariable (BoxDist : ℝ)', 'fact', ': BoxDist = BoxDist'),
            ('open Challenge in\nlemma other : True := trivial', 'fact', ': BoxDist'),
            ('section\nopen Challenge\nend\ndef BoxDist : Prop := True', 'fact', ': BoxDist'),
            ('section S\nnamespace A.B\nopen Challenge\nend A.B\nend S', 'fact', ': BoxDist'),
            ('open Challenge hiding IsStatic BoxDist', 'fact', ': BoxDist'),
            ('open Challenge (IsStatic IsCausal)', 'fact', ': BoxDist'),
            ('open scoped Challenge', 'fact', ': BoxDist'),
            ('open Challenge', 'fact', ': Other.BoxDist'),
        ]
        for context, name, signature in cases:
            source = f'{head}{context}\ntheorem {name} {signature} := by\n{proof_body}'
            with self.subTest(context=context, signature=signature), self.assertRaisesRegex(ValueError, 'no frozen Challenge'):
                ev.lemma_probe(source, 'Solution.Vault.transfer.' + name, challenge)
        for context in ('open BigOperators Challenge', 'open Challenge BigOperators', 'open Challenge (IsStatic IsCausal)',
                        'open Challenge hiding BoxDist', 'open Challenge\nsection\nend', 'open Challenge\nsection A.B\nend A.B'):
            source = VAULT.replace('Challenge.', '').replace('import Challenge\n', f'import Challenge\n{context}\n')
            with self.subTest(context=context):
                self.assertEqual(ev.lemma_probe(source, decl, challenge)[0], 8)
        local_open = VAULT.replace('Challenge.', '').replace('theorem fact', 'open Challenge in\ntheorem fact')
        self.assertEqual(ev.lemma_probe(local_open, decl, challenge)[0], 8)
        self.assertEqual(ev.lemma_probe(VAULT, decl, challenge)[0], 8)

    def test_vault_kernel_check_imports_and_checks_both_module_origins(self):
        sources = {}

        def compile_file(spec, binary, args):
            path = Path(args[-1])
            sources[path.name] = path.read_text()
            return ev.sandbox.SandboxResult(returncode=0, stdout='', stderr='', elapsed_ms=1)

        ctx = SimpleNamespace(lean_bin='lean', sysroot='sysroot', lean_path='mathlib', ro_binds=())
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        decl = 'Solution.Vault.transfer.fact'
        with patch.object(ev.sandbox, 'resolve_sandboxed_lean_context', return_value=ctx), \
                patch.object(ev.sandbox, 'run_sandboxed_tool', side_effect=compile_file):
            ev.compile_lean('Solution/Vault/transfer.lean', VAULT, challenge, decl)
        checker = sources['CheckVault.lean']
        self.assertIn('import Challenge\n', checker)
        self.assertIn('import Solution.Vault.transfer\n', checker)
        self.assertIn(f'env.getModuleIdxFor? `{decl} == env.getModuleIdx? `Solution.Vault.transfer', checker)
        self.assertIn('let some challengeMod := env.getModuleIdx? `Challenge', checker)
        self.assertIn('.contains n && env.getModuleIdxFor? n == some challengeMod', checker)

    def test_substituted_fixtures_and_live_challenge(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(ev, 'FIXTURES', Path(tmp)):
            for name in ('case2b_btn_aro2.lean', 'case4_aro_moonshot.lean', 'w1_falsifier_20.json', 'w1_semantic_queries_20.json'):
                put(Path(tmp) / name, (ROOT / 'docs/plans/v050/fixtures' / name).read_bytes())
            self.assertEqual(self.replay(self.manifest), 0)
            for name in ('case2b_btn_aro2.lean', 'case4_aro_moonshot.lean', 'w1_falsifier_20.json', 'w1_semantic_queries_20.json'):
                path = Path(tmp) / name
                raw = path.read_bytes()
                put(path, b'X' + raw[1:])
                self.reject(self.manifest)
                put(path, raw)
            run = Path(tmp) / 'live'
            put(run / '01_intake/Challenge.lean', b'X' * 3770)
            with self.assertRaisesRegex(ValueError, 'substituted'):
                ev.intake(run, ev.MOONSHOT)

    def test_archives_and_universal_gates(self):
        self.changes([('gates/universal/' + key, value) for key, value in [
            ('archival_replay/0/tree_sha256_after', sha('changed')), ('archival_replay/0/report/status', 'FAIL'),
            ('archival_replay/1/run_id', ev.BTN_RUN), ('archival_replay/0/challenge_sha256', ev.QUASAR),
            ('archival_replay/1/through_stage', 5), ('archival_replay/4/through_stage', 4),
            ('archival_replay/1/solution_files/0/loc', 216), ('archival_replay/1/solution_files/1/path', 'Solution/Main.lean'),
            ('archival_replay/1/proof_envelope_sha256', sha('other')),
            ('archival_replay/0/audit_receipt_sha256', sha('stale')), ('archival_replay', []),
            ('docker_l1/exit_code', 2), ('docker_l1/offline', False), ('host_lean_race/skipped', 1),
            ('venv_pytest/tests', 0), ('range_hygiene/violations', 1), ('range_hygiene/head_sha', 'd'*40)]])
        m = deepcopy(self.manifest)
        m['gates']['universal']['archival_replay'].pop()
        self.reject(m)

    def materialize(self, root):
        """Mirror the on-disk layout. Only controller observations go in measurements.json."""
        gates = deepcopy(self.manifest['gates'])
        w = gates['case1']
        folder = root / 'w1'
        checks = dict(trust_init=dict(scope='ephemeral', unchanged_keys=6,
                                      runner_sha256=digest((ROOT / 'scripts/ar-proof-runner.py').read_bytes())),
                      offline_bwrap=dict(Test='TestHostSemanticMathlibPinnedModel', Action='pass', Elapsed=0.25))
        for key, reason in [('dirty_source', 'dirty or untracked Mathlib working tree'),
                            ('coordinated_vectors', 'semantic sqlite digest rejected'),
                            ('unsigned_substitution', 'semantic receipt rejected'),
                            ('fabricated_row', 'lexical inventory digest rejected'),
                            ('deleted_final_match', 'lexical inventory digest rejected')]:
            checks[key] = dict(exit=2, reason=reason)
        verdicts = {side: dict(Counter(pair[side]['screen']['verdict'] for pair in w['screens'].values()))
                    for side in ('baseline', 'candidate')}
        summary = dict(passed=True, full_run=True, release_eligible=True, candidate=w['candidate'], baseline=w['baseline'],
                       fixtures_sha256=w['fixtures_sha256'], evaluator_sha256=digest((ROOT / 'scripts/ar-w1-eval.py').read_bytes()),
                       falsifier=dict(restart_parity=w['restart_parity'], passed=True, verified_hard_prunes=['F1', 'F2'],
                                      soft_warnings=['D1'], defects_warned=['D1'], verdicts=verdicts,
                                      unsupported_rate=0.2, false_hard_prunes=[]),
                       semantic=dict(self.manifest['metrics']['case1']['semantic'], receipt_sha256=w['semantic_receipt_sha256'],
                                     passed=True, checks=checks, row_count=219712))
        put(folder / 'w1_eval_summary.json', summary)
        for name, pair in w['screens'].items():
            for side, result in pair.items():
                put(folder / 'falsifier_eval' / side / (name + '.json'), result)
                if 'kernel_replay_receipt' in result:
                    put(folder / 'falsifier_eval/receipts' / (name + '.json'), result['kernel_replay_receipt'])
        for mode, results in w['semantic'].items():
            for name, item in results.items():
                put(folder / 'semantic_eval' / mode / (name + '.json'), item)
        gates['case1'] = dict(tree_sha256=ev.tree_sha256(folder))
        for case, challenge in ev.PROOFS.items():
            g = gates[case]
            run = root / 'runs' / g['run_id']
            stage = run / '04_proof'
            put(run / '01_intake/problem.json', dict(run_id=g['run_id'], challenge_sha256=challenge, mode=g.pop('mode')))
            if case in ('case2b', 'case4'):
                fixture = 'case2b_btn_aro2.lean' if case == 'case2b' else 'case4_aro_moonshot.lean'
                put(run / '01_intake/Challenge.lean', (ev.FIXTURES / fixture).read_bytes())
            g.pop('pipeline_check')
            put(stage / 'proof_provenance.json', g.pop('proof_envelope'))
            put(run / '05_verify/audit-receipt.json', g.pop('audit_receipt')['receipt'])
            put(stage / 'Solution/Main.lean', {'case2b': LEAF_SOURCE, 'case3': QUASAR_TREES['after']['Solution/Main.lean']}.get(case, SOURCE))
            for key in ('run_ledger', 'colab_egress'):
                if key in g:
                    put(stage / (key + '.jsonl'), lines(g.pop(key)))
            if case == 'case2b':
                g.pop('semantic_index')
                g['mathlib_semantic'].pop('results')
                put(stage / 'proof_graph.json', g.pop('proof_graph'))
                for key in ('leaf_audits', 'critic_reviews'):
                    for name, value in g.pop(key).items():
                        put(stage / key / name, value)
                put(stage / 'blueprint_plan.json', dict(branches=[g.pop('committed_branch')]))
            elif case == 'case3':
                for field in ('protected_public_decls_before', 'protected_public_decls_after', 'metric', 'solution_sources'):
                    g.pop(field)
                put(stage / 'simplify_receipt.json', g.pop('simplify_receipt'))
            elif case == 'case4':
                g['colab'].pop('boundary')
                g['colab'].pop('usage')
                for event in g['colab']['recovery'].values():
                    interrupted = root / 'runs' / event['run_id']
                    put(interrupted / '01_intake/problem.json', dict(run_id=event['run_id'], mode=event.pop('mode'),
                                                                   challenge_sha256=ev.ARO2))
                    put(interrupted / '01_intake/Challenge.lean', (ev.FIXTURES / 'case2b_btn_aro2.lean').read_bytes())
                    put(interrupted / '04_proof/proof_provenance.json', event.pop('proof_envelope'))
                    put(interrupted / '04_proof/run_ledger.jsonl', lines(event.pop('run_ledger')))
                    put(interrupted / '04_proof/colab_egress.jsonl', lines([event.pop('settlement')]))
                    event.pop('pipeline_check')
                v = g['vault']
                vault = stage / 'lemma_vault'
                put(vault / 'index.json', v.pop('index'))
                put(vault / 'transfer.lean', v.pop('source').encode())
                put(vault / 'receipts' / ('transfer-' + digest(VAULT.encode())[:8] + '.json'), v.pop('receipt'))
                v.pop('probe')
                pc = g.pop('pc')
                round_dir = run / '07_referee/rounds/r1'
                put(run / '07_referee/pc_decision.json', pc['decision'])
                put(round_dir / 'round_receipt.json', pc['round_receipt'])
                for i, r in enumerate(pc['reviews'], 1):
                    put(round_dir / f'c{i}_review.json', r)
                put(round_dir / 'snapshot/contour0_receipt.json', g.pop('aro_bench')['contour0'])
                put(round_dir / 'snapshot/table_metrics.json', b'metrics')
                g.pop('export_docx')
                g.pop('stage7')
        put(root / 'archive-manifest.json', encode('manifest'))
        for entry in gates['universal'].pop('archival_replay'):
            run = root / 'runs' / entry['run_id']
            put(run / 'id', entry['run_id'])
            for f in entry.get('solution_files', []):
                put(run / '04_proof' / f['path'], QUASAR_TREES['before'][f['path']])
        put(root / 'measurements.json', gates)
        put(root / 'candidate', b'candidate')
        (root / 'candidate').chmod(0o700)
        return sha(gates)

    def test_collection_replays_candidate_and_rejects_file_tampering(self):
        # BTN and Quasar historical bytes are intentionally not published in
        # Git. Exercise real intake for the two shipped fixtures and actual
        # canonical artifact readers and signatures for every proof case.
        real_intake = ev.intake
        gates = self.manifest['gates']

        def intake(run, challenge):
            if challenge in (ev.BTN, ev.QUASAR):
                return 'STANDARD'
            return real_intake(run, challenge)

        drift_query = None

        def execute(*args):
            if args[0] == 'git':
                return b''
            if '--check-range' in args:
                return b'checked, 0 violations'
            if args[1] == 'version':
                return f'autoresearcher 0.5.0 ({REV})'.encode()
            if args[1] == 'mathlib-semantic':
                if args[args.index('--limit') + 1] == '1':
                    self.assertIn('--query=dual norm', args)
                    return encode(gates['case2b']['mathlib_semantic']['results'])
                self.assertIn('10', args)
                mode = 'hybrid' if '--hybrid=true' in args else 'dense'
                row, = [r for r in gates['case1']['semantic'][mode].values() if '--query=' + r['query'] in args]
                hits = deepcopy(row['top10'])
                if (mode, row['id']) == drift_query:
                    hits[0]['signature'] = 'different'
                return encode(hits)
            if args == ('colab', 'usage'):
                return b'Current balance: 1750.00 compute units\nUsage rate: 0/hr\nActive assignments: 0\n'
            if args == ('colab', 'sessions'):
                return b'No active sessions found on server.\n'
            if args[1] == 'pipeline-check':
                self.assertIn('--json', args)
                self.assertEqual(args[2], '--through-stage')
                return encode(dict(mode='live', status='PASS', through_stage=int(args[3])))
            if '--emit-table-metrics' in args:
                put(args[-1], b'metrics')
                return b''
            if args[1] == 'table-check':
                return b'TABLE CHECK OK aro-bench tab:aro-bench'
            self.assertEqual(args[1], 'export-docx')
            put(args[args.index('--out') + 1], b'docx')
            return encode(gates['case4']['export_docx'])

        def archive_snapshot(args):
            entries = deepcopy(gates['universal']['archival_replay'])
            for entry in entries:
                tree = ev.tree_sha256(args.runs_dir / entry['run_id'])
                entry.update(tree_sha256_before=tree, tree_sha256_after=tree)
            return entries

        # The real executable lookup must succeed even when L1 mounts /tmp noexec.
        with tempfile.TemporaryDirectory(dir=os.environ.get('GOTMPDIR')) as tmp, patch.object(ev, 'head', return_value=REV), \
                patch.object(ev, 'intake', side_effect=intake), patch.object(ev, 'compile_lean') as lean, \
                patch.object(ev, 'archives', side_effect=archive_snapshot), patch.object(ev, 'measure_go', side_effect=self.measured) as probe, \
                patch.object(ev, 'command', side_effect=execute) as cli, patch.object(ev, 'datetime') as clock, \
                redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            clock.now.return_value.isoformat.return_value = NOW
            root = Path(tmp)
            pin = self.materialize(root)
            output = root / 'out.json'
            args = ['--evidence-dir', tmp, '--evidence-sha256', pin, '--binary', str(root / 'candidate'),
                    '--clearance-policy', str(self.policy_path), '--out', str(output)]
            self.assertEqual(ev.main(args), 0)
            self.assertEqual([c.args[3] for c in cli.call_args_list if c.args[1] == 'pipeline-check'], ['5'] * 4 + ['4', '4', '7'])
            self.assertEqual(sum(c.args[1] == 'mathlib-semantic' for c in cli.call_args_list), 41)
            self.assertEqual(lean.call_count, 3)
            self.assertIn('fail_if_success (solve | simp)', lean.call_args.args[1])
            result = json.loads(output.read_bytes())
            self.assertEqual(result['metrics'], self.manifest['metrics'])
            self.assertEqual(self.replay(result), 0)
            stage = root / 'runs/new-case2b/04_proof'
            original = output.read_bytes()
            for drift_query in [('hybrid', 'Q01'), ('dense', 'Q20')]:
                self.assertNotEqual(ev.main(args), 0)
                self.assertEqual(output.read_bytes(), original)
            drift_query = None
            drift = self.measured(probe.call_args.args[0])
            next(iter(drift['after']['decls'].values()))['InterfaceFingerprint'] = 'changed'
            probe.side_effect = None
            probe.return_value = drift
            self.assertNotEqual(ev.main(args), 0)
            probe.side_effect = self.measured
            self.assertEqual(output.read_bytes(), original)
            for artifact in [stage / 'run_ledger.jsonl', stage / 'proof_graph.json', next((stage / 'leaf_audits').iterdir()),
                             root / 'runs/recovered-sigterm/04_proof/run_ledger.jsonl',
                             root / 'runs/recovered-sigkill/04_proof/colab_egress.jsonl',
                             stage.parent / '05_verify/audit-receipt.json', root / 'runs/new-case4/01_intake/Challenge.lean']:
                raw = artifact.read_bytes()
                put(artifact, raw + b' ')
                self.assertNotEqual(ev.main(args), 0)
                self.assertEqual(output.read_bytes(), original)
                put(artifact, raw)
            put(root / 'measurements.json', b'{}')
            self.assertNotEqual(ev.main(args), 0)

    def test_live_usage_requires_unambiguous_zero_inventory(self):
        usage = b'Current balance: 1545.1239 compute units\nUsage rate: 0/hr\nActive assignments: 0\n'
        empty = b'[colab] No active sessions found on server.\n'
        with patch.object(ev, 'command', side_effect=[usage, empty]):
            self.assertEqual(ev.live_usage()['balance_mcu'], 1545123)
        for observations in ([usage, b''], [usage, b'[?] unknown'], [usage, empty + b'[orphan]'],
                             [usage.replace(b'assignments: 0', b'assignments: 1'), empty], [usage + usage, empty]):
            with self.subTest(observations=observations), patch.object(ev, 'command', side_effect=observations):
                with self.assertRaises(ValueError):
                    ev.live_usage()

    def test_production_measurement_uses_real_public_interface_and_selector(self):
        raw = b'namespace Solution.Main\ndef x : Nat := 1\ntheorem quasar : x = x := by rfl\nend Solution.Main\n'
        result = ev.measure_go({'before': {'Solution/Main.lean': raw},
                                'after': {'Solution/Main.lean': raw.replace(b':= 1', b':= 2')}})
        self.assertEqual(result['before']['loc'], 4)
        self.assertEqual(result['before']['count'], 2)
        self.assertNotEqual(result['before']['decls'], result['after']['decls'])
        matrix = json.loads((ROOT / 'internal/proof/colab_runtime_matrix.json').read_bytes())
        live = matrix['tiers']['tier_32b']['preflight_status'] == 'verified_live'
        self.assertEqual(result['boundary'], [{'balance_mcu': 1375000, 'tier': 'tier_8b'},
                                              {'balance_mcu': 1375010, 'tier': 'tier_32b' if live else 'tier_8b'}])
        if not live:
            cu = deepcopy(self.manifest['gates']['case4']['colab'])
            cu['boundary'] = result['boundary']
            with self.assertRaises(ValueError):
                ev.colab(cu, ev.trust(self.policy))
            with patch.object(ev, 'compile_lean'), patch.object(ev, 'measure_go', return_value=self.go_observations):
                with self.assertRaisesRegex(ValueError, 'evidence mismatch'):
                    ev.validate_manifest(self.manifest, REV, self.policy)

    def test_tree_hash_covers_empty_entries_and_rejects_symlinks(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            empty = ev.tree_sha256(root)
            put(root / 'entry', b'')
            first = ev.tree_sha256(root)
            self.assertNotEqual(first, empty)
            put(root / 'entry', b'changed')
            self.assertNotEqual(first, ev.tree_sha256(root))
            (root / 'alias').symlink_to('entry')
            with self.assertRaises(ValueError):
                ev.tree_sha256(root)


if __name__ == '__main__':
    unittest.main()
