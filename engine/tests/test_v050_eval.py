"""Frozen v0.5.0 acceptance vectors. No GPU, network, user keys or Python packages."""

import base64
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from functools import lru_cache
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location('v050_eval', ROOT / 'scripts/ar-v050-eval.py')
ev = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(ev)
REV = 'c' * 40
NOW = '2026-12-21T12:00:00Z'
TINY = ('Goedel-LM/Goedel-Prover-V2-8B', 'dfd02e6271a58375dfbf3ece0175277cf6b6a89a')
LARGE = ('Goedel-LM/Goedel-Prover-V2-32B', '851bf85d329b0f819e1a44db30e05d16e07d15c0')
SOURCE = b'theorem parent : True := by trivial\n'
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


def wave_one():
    names = ['w1_falsifier_20.json', 'w1_semantic_queries_20.json']
    hashes = {name: digest((ev.FIXTURES / name).read_bytes()) for name in names}
    items, queries = (json.loads((ev.FIXTURES / name).read_bytes()) for name in names)
    sources = [ev.w1.TRANSLATOR, ev.w1.SOLVER, 'scripts/ar-falsify-num.py', 'engine/v6/semantic_mathlib.py']
    old = {sources[0]: 'b08a089961e25ba2894721488f4d4d64605852e533a612db49e9daa6ed602ad3',
           sources[1]: '1f4b14c7485d069e7ff956b7fe9a8b7692ab1842cf79b3e4d6501619990d7c56'}
    active = {'a': 'active', 'b': 'active', 'c': 'active'}
    g = dict(tree_sha256=sha('w1'), fixtures_sha256=hashes, semantic_receipt_sha256=sha('index'),
             baseline=dict(commit='fe4f429a8fc025f4545b367d0ce6bb10167dad10', binary_sha256=sha('old'), source_sha256=old),
             candidate=dict(commit=REV, binary_sha256=sha('new'),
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
            entry['solution_files'] = [dict(path='Solution/Main.lean', loc=217, sha256=sha('Main'))] + [
                dict(path=f'Solution/Q{i}.lean', loc=215, sha256=sha(i)) for i in range(8)]
        result['archival_replay'].append(entry)
    return result


def proof(case, name):
    run = 'new-' + case
    challenge = ev.PROOFS[case]
    mode = {'case2a': 'fast_pass', 'case3': 'imported_verified'}.get(case, 'blueprint_portfolio')
    a = audit(challenge, name, b'line\n' * 1743 if case == 'case3' else SOURCE)
    p = dict(schema_version='ar.proof_provenance.v2', engine_version='0.5.0', run_id=run, challenge_sha256=challenge,
             prover_family='openai', strategist_family='', contributing_families=['openai'], stage_4_mode=mode,
             status='proved', authoritative=True, ledger_head_seq=1, ledger_head_sha256=sha('head'),
             run_meta_sha256=sha('meta'), guard_state_sha256=sha('guard'), proof_graph_sha256=sha('graph'),
             falsify_log_sha256=sha('log'), obstructions_sha256=sha('obs'), lemma_vault_index_sha256=sha('vault'),
             audit_receipt_sha256=sha(a), simplify_receipt_sha256=sha('simplify'), citations_trace_sha256='', barrier_report_sha256='')
    return dict(run_id=run, mode='STANDARD', proof_envelope={'provenance': p}, audit_receipt=dict(passed=True, receipt=a),
                pipeline_check=dict(command='pipeline-check --through-stage 5', run_id=run,
                                    report=dict(mode='live', status='PASS', through_stage=5)))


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
        gates = dict(identity=identity, case1=wave_one(), case2a=btn, case2b=cls.leaf(), case3=cls.quasar(),
                     case4=cls.moonshot(), universal=universal())
        cls.manifest = ev.evaluate(gates, REV, cls.policy)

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
        if 'simplify_receipt' in g:
            p['simplify_receipt_sha256'] = sha(g['simplify_receipt'])
        p['audit_receipt_sha256'] = sha(g['audit_receipt']['receipt'])
        env['signature'] = cls.sign('proof-meta', p)
        g['proof_envelope_sha256'] = g['pipeline_check']['proof_envelope_sha256'] = sha(env)

    @classmethod
    def leaf(cls, attempts=((LARGE, True),)):
        g = proof('case2b', 'btn_aro2_ellipsoidal_aarc_duality')
        run = g['run_id']
        g.update(mathlib_semantic=dict(run_id=run, command='mathlib-semantic', exit_code=0, receipt_sha256=sha('index'),
                                      query_sha256=sha('query'), results_sha256=sha('results'), result_count=10),
                 leaf_audits={}, colab_egress=[])
        p = g['proof_envelope']['provenance']
        p['open_prover_models'] = []
        ledger_event(g, 'contributor_enrolled', 'formalizer', epoch=0)
        ledger_event(g, 'epoch_reserved', 'blueprint_portfolio', family='')
        ledger_event(g, 'worker_launched', 'critic', 'critic1')
        ledger_event(g, 'worker_retired', 'critic', 'critic1')
        spec = ev.w1.request({'id': 'lemma1', 'lean_statement': '∀ n : ℕ, n ≤ n'})
        node = dict(node_id='lemma1', node_revision=1, parent_node_id='', depth=0, deps=[], critical=True,
                    lean_statement=spec['lean_statement'], tactic_family='arithmetic', falsify_spec=spec)
        branch = dict(branch_id='b01', lineage_id='l01', strategy_summary='bound', nodes=[node])
        role = dict(branch_id='b01', lineage_id='l01', revision=0, blueprint_sha256=sha(branch), verdict='PASS')
        review = dict(schema_version='ar.critic_review.v1', run_id=run, wave_epoch=1, critic_family='openai',
                      critic_model='gpt-6.3-astra', controller_tab_id='critic1', findings=[], timestamp_utc=NOW, **role)
        review['signature'] = cls.sign('critic-review', review)
        g['committed_branch'] = dict(branch, critic_review_sha256=sha(review))
        g['critic_reviews'] = {'1_l01_r0.json': review}
        p['critic_reviews_sha256'] = sha({'04_proof/critic_reviews/1_l01_r0.json': sha(review)})
        ledger_event(g, 'critic_reviewed', encode(role).decode(), 'critic1', artifact_sha256=sha(review))
        ledger_event(g, 'worker_launched', 'formalizer', 'formal1')
        ledger_event(g, 'worker_retired', 'formalizer', 'formal1')
        for i, ((repo, revision), solved) in enumerate(attempts, 1):
            small = repo == TINY[0]
            call = f'call{i:04}'
            name = 'ar-leaf-' + digest(run.encode())[:8] + '-' + call
            model = dict(model_repo=repo, model_revision_sha=revision, gpu='L4' if small else 'H100',
                         effective_dtype='fp8_per_tensor')
            session = dict(schema_version='ar.colab_egress.v1', run_id=run, epoch=1, session_name=name,
                           allow_colab_prover=True, authorization_source='cli_flag', **model)
            leaf = dict(call_id=call, branch_id='b01', node_id='lemma1', node_revision=1, leaf_decl='Solution.Main.lemma1',
                        goal_sha256=spec['lean_statement_sha256'])
            intent = dict(phase='intent', sanitized_ok=True, prompt_sha256=sha('prompt'),
                          worker_script_sha256=digest((ROOT / 'scripts/ar-colab-worker.py').read_bytes()),
                          timestamp_utc='2026-12-21T11:59:55Z', **session, **leaf)
            complete = dict(intent, phase='complete', timestamp_utc=NOW, elapsed_ms=5000, candidates_returned=16,
                            candidates_attempted_compile=1)
            files = dict(candidate_sha256=sha('candidate'), assembled_file='Solution/Main.lean', assembled_file_sha256=digest(SOURCE))
            if solved:
                a = dict(schema_version='ar.leaf_audit_receipt.v1', run_id=run, round=0, candidate_index=0,
                         isolated_passed=True, assembled_passed=True, sorry_before=1, sorry_after=0,
                         axioms=['Classical.choice'], verified_utc=NOW, **leaf, **files, **model)
                g['leaf_audits'][sha(a) + '.json'] = a
                complete.update(candidates_verified=1, selected_candidate_index=0, local_audit_receipt_sha256=sha(a))
            mcu = 50 if small else 250
            settle = dict(phase='session_settled', timestamp_utc='2026-12-21T12:00:01Z', session_started_utc='2026-12-21T11:59:00Z',
                          session_stopped_utc=NOW, elapsed_sec=60, conservative_rate_mcu_per_hr=3000 if small else 15000,
                          start_balance_mcu=1500000, stop_balance_mcu=1500000-mcu, session_cu_milli=mcu, **session)
            for event, record in [('open_prover_attempt', complete), ('colab_session_settled', settle)]:
                record['egress_event_sha256'] = sha(record)
                ledger_event(g, event, 'leaf-prover', name, family='', artifact_sha256=record['egress_event_sha256'])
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
                  interface_fingerprint='quasar : Bound', active_context_fingerprint='')}
        g.update(metric='paper.AnalyzeSolutionBytes', protected_public_decls_before=public,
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
    def moonshot(cls):
        g = proof('case4', 'aro_multistage_causal_transfer_hierarchy')
        run, p = g['run_id'], g['proof_envelope']['provenance']
        g['mode'] = 'BOUNDED_MOONSHOT'
        p.update(strategist_family='google', contributing_families=['google', 'openai'])
        recovery = {}
        for i, signal in enumerate(('SIGTERM', 'SIGKILL')):
            session = 'ar-leaf-abcdefgh-session' + str(i)
            recovery[signal] = dict(session_name=session, signal=signal, command='colab sessions', before=[session],
                                    after=[], recover_exit_code=0, orphan_sessions=0)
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

    def replay(self, m, pin=None):
        path = self.tmp / 'manifest.json'
        put(path, m)
        with patch.object(ev, 'head', return_value=REV), redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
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
        self.assertIs(ev.validate_manifest(m, REV, self.policy)['passed'], True)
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

    def test_only_32b_winning_leaf_counts(self):
        for attempts in [((TINY, True),), ((LARGE, False), (TINY, True)), ((LARGE, False),)]:
            with self.subTest(attempts=attempts):
                m = deepcopy(self.manifest)
                m['gates']['case2b'] = self.leaf(attempts)
                with self.assertRaisesRegex(ValueError, 'no pinned 32B leaf'):
                    ev.evaluate(m['gates'], REV, self.policy)
                self.reject(m)
        m = deepcopy(self.manifest)
        m['gates']['case2b'] = self.leaf(((LARGE, True), (TINY, False)))
        self.assertEqual(self.replay(m), 0)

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

    def test_vault_comments_do_not_pad_or_supply_challenge_references(self):
        challenge = (ev.FIXTURES / 'case4_aro_moonshot.lean').read_bytes()
        decl = 'Solution.Vault.transfer.fact'
        loc, probe = ev.lemma_probe(VAULT, decl, challenge)
        self.assertEqual(loc, 8)
        for tactic in ev.TACTICS:
            self.assertIn(f'fail_if_success (solve | {tactic})', probe)
        for source in (VAULT.replace('Challenge.', 'Other.') + '-- Challenge.IsStatic\n',
                       'theorem fact : Challenge.IsStatic 0 id := by\n' + '-- filler\n' * 10 + '  simp\n'):
            with self.assertRaises(ValueError):
                ev.lemma_probe(source, decl, challenge)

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
        summary = dict(passed=True, full_run=True, release_eligible=True, candidate=w['candidate'], baseline=w['baseline'],
                       fixtures_sha256=w['fixtures_sha256'], evaluator_sha256=digest((ROOT / 'scripts/ar-w1-eval.py').read_bytes()),
                       falsifier=dict(restart_parity=w['restart_parity'], passed=True, verified_hard_prunes=['F1', 'F2'],
                                      soft_warnings=['D1'], unsupported_rate=0.2, false_hard_prunes=[]),
                       semantic=dict(self.manifest['metrics']['case1']['semantic'], receipt_sha256=w['semantic_receipt_sha256'],
                                     passed=True, row_count=219712))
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
            put(stage / 'Solution/Main.lean', b'line\n' * 1743 if case == 'case3' else SOURCE)
            for key in ('run_ledger', 'colab_egress'):
                if key in g:
                    put(stage / (key + '.jsonl'), lines(g.pop(key)))
            if case == 'case2b':
                for key in ('leaf_audits', 'critic_reviews'):
                    for name, value in g.pop(key).items():
                        put(stage / key / name, value)
                put(stage / 'blueprint_plan.json', dict(branches=[g.pop('committed_branch')]))
            elif case == 'case3':
                put(stage / 'simplify_receipt.json', g.pop('simplify_receipt'))
            elif case == 'case4':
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
        gates['universal'].pop('archival_replay')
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

        def execute(*args):
            if args[0] == 'git':
                return b''
            if '--check-range' in args:
                return b'checked, 0 violations'
            if args[1] == 'version':
                return f'autoresearcher 0.5.0 ({REV})'.encode()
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

        with tempfile.TemporaryDirectory() as tmp, patch.object(ev, 'head', return_value=REV), \
                patch.object(ev, 'intake', side_effect=intake), patch.object(ev, 'compile_lean') as lean, \
                patch.object(ev, 'archives', return_value=gates['universal']['archival_replay']), \
                patch.object(ev, 'command', side_effect=execute) as cli, \
                redirect_stderr(io.StringIO()), redirect_stdout(io.StringIO()):
            root = Path(tmp)
            pin = self.materialize(root)
            output = root / 'out.json'
            args = ['--evidence-dir', tmp, '--evidence-sha256', pin, '--binary', str(root / 'candidate'),
                    '--clearance-policy', str(self.policy_path), '--out', str(output)]
            self.assertEqual(ev.main(args), 0)
            self.assertEqual([c.args[3] for c in cli.call_args_list if c.args[1] == 'pipeline-check'], ['5'] * 4 + ['7'])
            self.assertEqual(lean.call_count, 3)
            self.assertIn('fail_if_success (solve | simp)', lean.call_args.args[1])
            result = json.loads(output.read_bytes())
            self.assertEqual(result['metrics'], self.manifest['metrics'])
            self.assertEqual(self.replay(result), 0)
            stage = root / 'runs/new-case2b/04_proof'
            original = output.read_bytes()
            for artifact in [stage / 'run_ledger.jsonl', next((stage / 'leaf_audits').iterdir()),
                             stage.parent / '05_verify/audit-receipt.json', root / 'runs/new-case4/01_intake/Challenge.lean']:
                raw = artifact.read_bytes()
                put(artifact, raw + b' ')
                self.assertNotEqual(ev.main(args), 0)
                self.assertEqual(output.read_bytes(), original)
                put(artifact, raw)
            put(root / 'measurements.json', b'{}')
            self.assertNotEqual(ev.main(args), 0)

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
