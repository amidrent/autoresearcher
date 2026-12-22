"""Offline Wave 2 acceptance vectors; no live credentials, models or GPU."""

import base64
import contextlib
from copy import deepcopy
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
SPEC = importlib.util.spec_from_file_location('w2_eval', ROOT / 'scripts/ar-w2-eval.py')
w2 = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(w2)
REV = 'c' * 40
STAMP = '2026-12-01T12:00:00Z'
A, B, C, D, E = w2.GATES


def encode(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, separators=(',', ':')).encode()


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def sha(value):
    return digest(encode(value))


def lines(records):
    return b''.join(encode(r) + b'\n' for r in records)


def event(row):
    return dict(row, egress_event_sha256=sha(row))


def matrix():
    return {
        'matrix': {
            'STANDARD_openai': {'contributors': ['openai'], 'pc_clean': ['anthropic', 'deepseek', 'google']},
            'STANDARD_deepseek': {'contributors': ['deepseek'], 'pc_clean': ['anthropic', 'google', 'openai']},
            'MOONSHOT': {'contributors': ['google', 'openai'], 'pc_clean': ['anthropic', 'deepseek']},
        },
        'rejected_routes': ['STANDARD_mixed_deepseek', 'MOONSHOT_deepseek', 'MOONSHOT_single_family', 'insufficient_pc'],
        'recovery': dict(admission_age_hours=25, recover_invocations=2, model_launches=0, duplicate_terminals=0,
                         critic_without_ledger=True, complete_without_ledger=True, intent_without_complete=True,
                         crash_after_interrupted=True, orphan_receipt_sha256=sha('orphan'), inflight_settled=True,
                         paid_before_first_intent=dict(effective_dtype='uninitialized', calls=0, session_cu_milli=42, session_settled=True),
                         reused_session=dict(leaves=2, settlements=1, session_cu_milli=123, cumulative_cu_milli=123)),
        'account_lag': {
            'run_a': dict(run_id='run-A', settled_sec=120, unbilled_mcu=100),
            'run_b': dict(run_id='run-B', start_sec=120, settled_sec=240, start_prior_lag_mcu=100, first_balance_mcu=54100,
                          first_rejected=True, start_balance_mcu=54150, stop_balance_mcu=54050, settled_mcu=100, unbilled_mcu=100),
            'run_c': dict(run_id='run-C', start_sec=420, balance_mcu=54050, prior_lag_mcu=100, reserve_rejected=True, provisions=0),
        },
        'watchdog': dict(completed_mcu=26000, inflight_mcu=3700, margin_mcu=400, cap_mcu=30000, stopped=True),
        'tamper_rejections': sorted(w2.TAMPERS),
        'v2_import': dict(inherited_models=1, destination_attempts=0),
        'host_lean_race': dict(exit_code=0, tests=50, skipped=0),
        'venv_pytest': dict(exit_code=0, tests=100, skipped=0),
        'range_hygiene': dict(base_sha='b'*40, head_sha=REV, violations=0),
        'archival_replay': [dict(run_id=k, through_stage=5, archive_manifest_sha256=sha('archive'),
                                 tree_sha256_before=sha(k), tree_sha256_after=sha(k), passed=True)
                            for k in ['BTN-STD-1', 'Quasar-GD', 'bsu-t1', 'bsu-t2', 'moonshot-tuza-1981']],
    }


class TestWave2(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        # As in the production PC runner, only the system OpenSSL CLI handles
        # Ed25519. The disposable test principal never enters a manifest.
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.tmp = Path(tmp.name)
        cls.openssl('genpkey', '-algorithm', 'Ed25519', '-out', 'ephemeral')
        pub = cls.openssl('pkey', '-in', 'ephemeral', '-pubout', '-outform', 'DER')[-32:]
        cls.policy = {'sweep_pub': base64.b64encode(pub).decode(), 'model_family_map': {'gpt-6.3-astra': 'openai'},
                      'redteam_pubs': {'openai': base64.b64encode(pub).decode()}}
        cls.manifest = cls.build()
        cls.binary = cls.tmp / 'candidate'
        cls.binary.write_bytes(b'fixture binary')
        cls.binary.chmod(0o700)
        cls.t4 = cls.build_t4()

    @classmethod
    def openssl(cls, *args):
        return subprocess.check_output(['/usr/bin/openssl', *args], cwd=cls.tmp, timeout=10)

    @classmethod
    def sign(cls, domain, obj):
        (cls.tmp / 'message').write_bytes(f'autoresearcher/v4/{domain}/v1\0'.encode()+encode(obj))
        sig = cls.openssl('pkeyutl', '-sign', '-rawin', '-inkey', 'ephemeral', '-in', 'message')
        return base64.b64encode(sig).decode()

    @classmethod
    def build(cls):
        a = dict(command='proof-run', stage_4_mode='fast_pass', subprocesses=['hc-space', 'lean'], worker_roles=['formalizer'],
                 colab_subprocess_count=0, critic_calls=0, critic_reviews_dir_absent=True, colab_egress_absent=True)
        b = dict(authorization_rejections=dict(explicit_false_cli=True, private_cli=True, private_public=True),
                 cli_denylist_rejections=dict(missing=True, unreadable=True, malformed=True, zero_hashes=True, default_0644=True, default_hardlink=True),
                 unicode_parity={'ﬁ': 'fi', 'ＡＢＣ': 'abc', 'ß': 'ss', 'İ': 'i\u0307', 'short_subtoken_ignored': True},
                 rounds=[dict(round=i, prompt_sha256=sha(i), leaked_tokens=0) for i in range(4)], leaked_tokens=0)
        run_id = 'run-live'
        ledger = []

        def append(name, role, tab='', family='openai', epoch=1, **extra):
            entry = dict(schema_version='ar.run_ledger.v1', run_id=run_id, event=name, seq=len(ledger)+1,
                         prev_entry_sha256=sha(ledger[-1]) if ledger else '', family=family, role=role,
                         controller_tab_id=tab, epoch=epoch, timestamp_utc=STAMP, **extra)
            entry['signature'] = cls.sign('run-ledger', entry)
            ledger.append(entry)
            return entry

        append('contributor_enrolled', 'formalizer', epoch=0)
        append('epoch_reserved', 'blueprint_portfolio', family='')
        revisions = []
        for rev, verdict in enumerate(('REVISE_SKETCH', 'PASS')):
            tab = f'ar-proof-critic{rev}'
            append('worker_launched', 'critic', tab)
            append('worker_retired', 'critic', tab)
            role = dict(lineage_id='l01', branch_id='b01', revision=rev, blueprint_sha256=sha(rev), verdict=verdict)
            review = dict(schema_version='ar.critic_review.v1', run_id=run_id, wave_epoch=1, critic_family='openai',
                          critic_model='gpt-6.3-astra', controller_tab_id=tab, timestamp_utc=STAMP,
                          findings=[] if rev else [dict(category='logic_gap', severity='major', node_id='base', detail='Missing step')], **role)
            review['signature'] = cls.sign('critic-review', review)
            entry = append('critic_reviewed', encode(role).decode(), tab, artifact_sha256=sha(review))
            revisions.append(dict(file_sha256=sha(review), review=review, ledger_entry=entry.copy()))
        final = revisions[-1]['file_sha256']
        c = dict(revisions=revisions, branch_sequence=['b01', 'b02'], max_rev=1, pass_then_replacement=['PASS', 'replacement', 'r1'],
                 directly_reviewed=dict(critic_review_sha256=final, lineage_exhausted=False, exhausted_prior_critic_sha256=''),
                 exhausted_replacement=dict(critic_review_sha256='', lineage_exhausted=True, exhausted_prior_critic_sha256=final),
                 fallback_verdict='INCONCLUSIVE_FALLBACK', resigned_tamper_rejected=True)
        append('worker_launched', 'formalizer', 'ar-proof-formalizer')
        append('worker_retired', 'formalizer', 'ar-proof-formalizer')
        model = dict(model_repo='Goedel-LM/Goedel-Prover-V2-8B', model_revision_sha='dfd02e6271a58375dfbf3ece0175277cf6b6a89a',
                     gpu='L4', effective_dtype='fp8_per_tensor')
        name = 'ar-leaf-'+digest(run_id.encode())[:8]+'-call0001'
        session = dict(schema_version='ar.colab_egress.v1', run_id=run_id, epoch=1, session_name=name, allow_colab_prover=True,
                       authorization_source='cli_flag', **model)
        leaf = dict(call_id='call0001', branch_id='b01', node_id='target', node_revision=1, leaf_decl='Solution.Main.w2_ellipsoidal_support_upper',
                    goal_sha256='eed49b252e0d5ee6076ce4fb561628427350b38e80863a2782eb4dfd723a71d2')
        intent = dict(phase='intent', sanitized_ok=True, prompt_sha256=sha('sanitized'), worker_script_sha256=digest((ROOT/'scripts/ar-colab-worker.py').read_bytes()),
                      timestamp_utc='2026-12-01T11:59:40Z', **session, **leaf)
        files = dict(candidate_sha256=sha('candidate'), assembled_file='Solution/Main.lean', assembled_file_sha256=sha('assembled'))
        receipt = dict(schema_version='ar.leaf_audit_receipt.v1', run_id=run_id, round=0, candidate_index=0, sorry_before=1, sorry_after=0,
                       isolated_passed=True, assembled_passed=True, axioms=['Classical.choice', 'propext'], verified_utc=STAMP, **leaf, **model, **files)
        complete = event(dict(intent, phase='complete', timestamp_utc=STAMP, elapsed_ms=20000, candidates_returned=16, candidates_attempted_compile=1,
                              candidates_verified=1, selected_candidate_index=0, local_audit_receipt_sha256=sha(receipt)))
        settle = event(dict(phase='session_settled', timestamp_utc='2026-12-01T12:00:01Z', session_started_utc='2026-12-01T11:59:00Z',
                            session_stopped_utc='2026-12-01T12:00:00.000000001Z', elapsed_sec=61, conservative_rate_mcu_per_hr=3000,
                            start_balance_mcu=100000, stop_balance_mcu=99980, session_cu_milli=51, **session))
        egress = [intent, complete, settle]
        for kind, record in [('open_prover_attempt', complete), ('colab_session_settled', settle)]:
            append(kind, 'leaf-prover', name, family='', artifact_sha256=record['egress_event_sha256'])
        binding = dict(round=0, model_repo=model['model_repo'], model_revision_sha=model['model_revision_sha'],
                       local_audit_receipt_sha256=sha(receipt), egress_event_sha256=complete['egress_event_sha256'], **files, **leaf)
        attr = dict(model_id=model['model_repo'], model_revision_sha=model['model_revision_sha'], gpu='L4', effective_dtype='fp8_per_tensor',
                    calls=1, verified_leaves=1, cumulative_cu_milli=51, cumulative_cu=0.051, verified_leaf_bindings=[binding])
        provenance = dict(schema_version='ar.proof_provenance.v2', engine_version='0.5.0.dev2', run_id=run_id, challenge_sha256=sha('challenge'),
                          prover_family='openai', strategist_family='', contributing_families=['openai'], stage_4_mode='blueprint_portfolio',
                          status='proved', authoritative=True, ledger_head_seq=len(ledger), ledger_head_sha256=sha(ledger[-1]),
                          run_meta_sha256=sha('meta'), guard_state_sha256=sha('guard'), proof_graph_sha256=sha('graph'), falsify_log_sha256=sha('log'),
                          obstructions_sha256=sha('obs'), lemma_vault_index_sha256=sha('vault'), audit_receipt_sha256=sha('audit'),
                          simplify_receipt_sha256=sha('simplify'), citations_trace_sha256='', barrier_report_sha256='', open_prover_models=[attr],
                          critic_reviews_sha256=sha({f'04_proof/critic_reviews/1_l01_r{i}.json': r['file_sha256'] for i, r in enumerate(revisions)}),
                          colab_egress_sha256=digest(lines(egress)))
        envelope = dict(provenance=provenance, signature=cls.sign('proof-meta', provenance))
        d = dict(command='proof-run', run_id=run_id, json_file_sha256='9a9917e6bc16dba5f65f1305dcb9fd9c72ca3c958e65df87196a0ce50e975534',
                 lean_source_sha256='4ec87fc39dc6f2f60ad88eb999f960d15c3d6013de7ff181dd01fe292b81b38b',
                 baseline_tactics_verified_failing=['rfl', 'simp', 'linarith', 'nlinarith', 'positivity', 'ring'], proof_envelope=envelope,
                 leaf_audits={sha(receipt)+'.json': receipt}, colab_egress=egress, run_ledger=ledger,
                 pipeline_check=dict(command='pipeline-check --through-stage 5', run_id=run_id, proof_envelope_sha256=sha(envelope),
                                     report=dict(mode='live', status='PASS', through_stage=5)),
                 sessions=dict(normal_exit=dict(before=[], after=[], orphan_sessions=0),
                               sigterm_recovery=dict(before=[], after=[], orphan_sessions=0, signal='SIGTERM', recover_exit_code=0)))
        return dict(schema_version='ar.w2_acceptance_manifest.v1', engine_version='0.5.0.dev2', git_head_sha=REV, passed=True,
                    gates={A: a, B: b, C: c, D: d, E: matrix()})

    @classmethod
    def reseal(cls, g):
        env = g['proof_envelope']
        p, events = env['provenance'], g['colab_egress']
        paid = iter(r for r in events if r['phase'] in ('complete', 'session_settled'))
        prev = ''
        for seq, entry in enumerate(g['run_ledger'], 1):
            if entry['event'] in ('open_prover_attempt', 'colab_session_settled'):
                row = next(paid)
                row['egress_event_sha256'] = w2.event_digest(row)
                entry.update(artifact_sha256=row['egress_event_sha256'], controller_tab_id=row['session_name'],
                             timestamp_utc=row['timestamp_utc'])
                if row.get('candidates_verified'):
                    binding, = p['open_prover_models'][0]['verified_leaf_bindings']
                    binding.update(egress_event_sha256=row['egress_event_sha256'])
            entry.update(seq=seq, prev_entry_sha256=prev, run_id=g['run_id'])
            entry.pop('signature', None)
            entry['signature'] = cls.sign('run-ledger', entry)
            prev = sha(entry)
        p.update(run_id=g['run_id'], ledger_head_sha256=prev, ledger_head_seq=len(g['run_ledger']),
                 colab_egress_sha256=digest(lines(events)))
        env['signature'] = cls.sign('proof-meta', p)
        g['pipeline_check']['proof_envelope_sha256'] = sha(env)
        if p['status'] == 'interrupted':
            g['first_ledger_sha256'] = digest(lines(g['run_ledger']))

    @classmethod
    def build_t4(cls, initialized=False, decl='Solution.Main.w2_ellipsoidal_support_upper'):
        live = deepcopy(cls.manifest['gates'][D])
        live['problem_id'] = 'problem-live'
        for entry in live['run_ledger'][:-2]:
            entry['timestamp_utc'] = '2026-12-01T11:58:00Z'
        live['sessions'].pop('sigterm_recovery')
        intent, complete, bill = live['colab_egress']
        profile = dict(model_repo='AI-MO/Kimina-Prover-RL-1.7B', model_revision_sha='1dfd2228afcc35b16eb008a81dfc2b2707750f78',
                       gpu='T4', effective_dtype='float16')
        reason = 'tier_8b_capacity_503'
        for row in live['colab_egress']:
            row.update(profile, gpu_cascade_reason=reason)
        receipt, = live['leaf_audits'].values()
        receipt.update(profile, leaf_decl=decl)
        intent['leaf_decl'] = complete['leaf_decl'] = decl
        live['leaf_audits'] = {sha(receipt) + '.json': receipt}
        complete['local_audit_receipt_sha256'] = sha(receipt)
        bill.update(conservative_rate_mcu_per_hr=1500, session_cu_milli=26)
        p = live['proof_envelope']['provenance']
        model, = p['open_prover_models']
        model.update(model_id=profile['model_repo'], model_revision_sha=profile['model_revision_sha'], gpu='T4',
                     effective_dtype='float16', cumulative_cu_milli=26, cumulative_cu=0.026)
        model['verified_leaf_bindings'][0].update(model_repo=profile['model_repo'], model_revision_sha=profile['model_revision_sha'],
                                                   local_audit_receipt_sha256=sha(receipt), leaf_decl=decl)
        live['audit_receipt'] = dict(schema_version='ar-v6.audit.v1', status='verified', failure_code='',
                                     challenge_path='01_intake/Challenge.lean', challenge_sha256=p['challenge_sha256'],
                                     solution_files=[dict(path='Solution/Main.lean', sha256=sha('assembled'), loc=8)],
                                     lean_version='Lean 4.35.0', target_decl=w2.TARGET, challenge_decl='Challenge.goal',
                                     resolved_proof_decl='Solution.Main.' + w2.TARGET, resolved_goal_decl='Challenge.goal',
                                     axioms=[], sorry_count=0, comparator_pass=True, leanchecker_pass=True, sandbox_enforced=True,
                                     sandbox_backend='bwrap-unshare-net', elapsed_ms=10, timestamp_utc=STAMP)
        p.update(engine_version='0.5.0', audit_receipt_sha256=sha(live['audit_receipt']))
        cls.reseal(live)
        refusal = dict(schema_version='ar.colab_refusal.v1', run_id=live['run_id'], problem_id='problem-live', epoch=1,
                       attempt=1, session_name=intent['session_name'], attempted_tier='tier_8b', attempted_gpu='L4',
                       next_cascade_reason=reason, zero_assignments_pre_stop=True, zero_assignments_post_stop=True,
                       balance_unchanged=True, timestamp_utc='2026-12-01T11:58:59Z')
        run = 'run-recovery'
        name = 'ar-leaf-' + digest(run.encode())[:8] + '-call0001'
        state = dict(schema_version='ar.colab_cu_state.v1', completed_sessions_mcu=26, high_water_total_mcu=26)
        recovery = dict(run_id=run, session_name=name, command='colab sessions', before=[name], after=[], orphan_sessions=0,
                        signal='SIGTERM', signal_utc=STAMP, recover_exit_code=0, repeat_recover_exit_code=0,
                        repeat_charge_mcu=0, repeat_launches=0, first_cu_state_sha256=sha(state), cu_state=state,
                        inflight_session=None, lease_count=0, proof_envelope=deepcopy(live['proof_envelope']), leaf_audits={},
                        pipeline_check=dict(command='pipeline-check --through-stage 4', run_id=run,
                                            report=dict(mode='live', status='PASS', through_stage=4)))
        ledger = deepcopy(live['run_ledger'])
        recovery['run_ledger'] = ledger if initialized else [ledger[0], ledger[1], ledger[-1]]
        recovery['run_ledger'].append(dict(schema_version='ar.run_ledger.v1', event='recovery_interrupted', family='',
                                           controller_tab_id='', role='', epoch=1, timestamp_utc='2026-12-01T12:00:02Z'))
        events = deepcopy(live['colab_egress'])
        recovery['colab_egress'] = events if initialized else events[-1:]
        for row in events:
            row.update(session_name=name, run_id=run)
        for key in ('candidates_verified', 'selected_candidate_index', 'local_audit_receipt_sha256'):
            del events[1][key]
        p = recovery['proof_envelope']['provenance']
        p.update(status='interrupted', audit_receipt_sha256='', simplify_receipt_sha256='')
        model, = p['open_prover_models']
        model.update(verified_leaves=0, verified_leaf_bindings=[])
        if not initialized:
            p.pop('critic_reviews_sha256')
            model.update(calls=0, effective_dtype='uninitialized')
            events[-1]['effective_dtype'] = 'uninitialized'
        cls.reseal(recovery)
        return dict(schema_version='ar.w2_t4_fallback_manifest.v1', engine_version='0.5.0', git_head_sha=REV, passed=True,
                    binary_sha256=digest(cls.binary.read_bytes()), binary_version=f'autoresearcher 0.5.0 ({REV})',
                    gates=dict(gate_d_live_t4_leaf=live, l4_refusal_observation=[refusal], sigterm_t4_recovery=recovery))

    def check_t4(self, m):
        return w2.validate_manifest_t4(m, REV, self.policy, self.binary)

    def test_t4_signed_qualified_leaf_and_recovery(self):
        for m in (self.t4, self.build_t4(initialized=True)):
            self.assertEqual(self.check_t4(m), m)
        parent = deepcopy(self.t4)
        live = parent['gates'][w2.T4_GATES[0]]
        live['audit_receipt'].update(
            target_decl='Solution.w2_noisy_ellipsoidal_tracking_effort',
            resolved_proof_decl='Solution.w2_noisy_ellipsoidal_tracking_effort',
            challenge_decl='Challenge.w2_noisy_ellipsoidal_tracking_effort',
            resolved_goal_decl='Challenge.w2_noisy_ellipsoidal_tracking_effort',
        )
        live['proof_envelope']['provenance']['audit_receipt_sha256'] = sha(live['audit_receipt'])
        self.reseal(live)
        self.assertEqual(self.check_t4(parent), parent)
        for bad in [dict(target_decl='Solution.w2_noisy_ellipsoidal_tracking_effort', resolved_proof_decl='Solution.wrong_theorem'),
                    dict(target_decl='Solution.A.parent', resolved_proof_decl='Solution.B.parent'),
                    dict(target_decl='', resolved_proof_decl=''),
                    dict(target_decl=' ', resolved_proof_decl=' '),
                    dict(target_decl='parent', resolved_proof_decl='Other.parent'),
                    dict(challenge_decl='Challenge.goal', resolved_goal_decl='Challenge.Challenge.goal'),
                    dict(challenge_decl=' ', resolved_goal_decl=' '),
                    dict(solution_files=[dict(path='Solution/Main.lean', sha256=sha('tampered'), loc=8)])]:
            bad_parent = deepcopy(parent)
            bad_live = bad_parent['gates'][w2.T4_GATES[0]]
            bad_live['audit_receipt'].update(bad)
            bad_live['proof_envelope']['provenance']['audit_receipt_sha256'] = sha(bad_live['audit_receipt'])
            self.reseal(bad_live)
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                self.check_t4(bad_parent)
        with self.assertRaisesRegex(ValueError, 'no verified fixture leaf'):
            self.check_t4(self.build_t4(decl='Solution.Main.unrelated'))
        for key, value in [('binary_version', 'autoresearcher 0.5.0.dev2'), ('binary_sha256', sha('other')),
                           ('git_head_sha', 'f' * 40), ('engine_version', '0.5.0.dev2'), ('passed', 1)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                self.check_t4(dict(self.t4, **{key: value}))

    def test_t4_independent_refusal_and_signal(self):
        d, f, s = w2.T4_GATES
        for gate, fields in [(f, dict(epoch=2, run_id='run-other', problem_id='other', attempted_gpu='A100', attempt=0,
                                      session_name='ar-leaf-00000000-call0001', timestamp_utc=STAMP, raw='unexpected',
                                      balance_unchanged=1, zero_assignments_pre_stop=False, zero_assignments_post_stop=False)),
                             (s, dict(before=[], after=['orphan'], orphan_sessions=1, command='reservation', signal='SIGKILL',
                                      signal_utc='2026-12-01T11:00:00Z', repeat_launches=1, repeat_charge_mcu=1, lease_count=1,
                                      inflight_session={}, first_cu_state_sha256=sha('other'), first_ledger_sha256=sha('other'),
                                      recover_exit_code=1, repeat_recover_exit_code=1))]:
            for key, value in fields.items():
                with self.subTest(gate=gate, key=key), self.assertRaises((ValueError, KeyError)):
                    m = deepcopy(self.t4)
                    obj = m['gates'][gate]
                    (obj[0] if gate == f else obj)[key] = value
                    self.check_t4(m)
        for case in ('missing', 'duplicate', 'predates', 'audit', 'pipeline', 'normal_exit', 'signature', 'ledger', 'settlement_pin'):
            with self.subTest(case=case), self.assertRaises((ValueError, KeyError)):
                m = deepcopy(self.t4)
                gates = m['gates']
                if case == 'missing':
                    gates[f] = []
                elif case == 'duplicate':
                    gates[f] *= 2
                elif case == 'predates':
                    gates[f][0]['timestamp_utc'] = '2025-01-01T00:00:00Z'
                elif case == 'settlement_pin':
                    gates[s]['colab_egress'][0]['worker_script_sha256'] = w2.WORKER_SHA
                    self.reseal(gates[s])
                elif case == 'audit':
                    gates[d]['audit_receipt']['sorry_count'] = 1
                elif case == 'pipeline':
                    gates[s]['pipeline_check']['report']['status'] = 'FAIL'
                elif case == 'normal_exit':
                    gates[d]['sessions']['normal_exit']['orphan_sessions'] = 1
                elif case == 'signature':
                    gates[s]['proof_envelope']['signature'] = base64.b64encode(bytes(64)).decode()
                else:
                    gates[s]['run_ledger'][-1]['event'] = 'recovery_preserved_proved'
                    self.reseal(gates[s])
                self.check_t4(m)

    def test_worker_migration_and_phase_wire(self):
        self.assertEqual(w2.WORKER_SHA, digest((ROOT / 'scripts/ar-colab-worker.py').read_bytes()))
        old = '3bcd714cc46e9d811e06124f6d6cb2f5cb32a862ab85e349157f1662bbae0881'
        self.assertEqual(w2.LEGACY_W2_WORKER_SHA, old)
        for gpu, profile in w2.PROFILES.items():
            r = dict(zip(w2.MODEL.split(), profile))
            r.update(phase='interrupted', worker_script_sha256=old)
            if gpu == 'T4':
                with self.assertRaises(ValueError):
                    w2.inference_pin(r)
            else:
                w2.inference_pin(r)
            with self.assertRaises(ValueError):
                w2.model_tuple(dict(r, effective_dtype='uninitialized'))
            with self.assertRaises(ValueError):
                w2.model_tuple(dict(r, effective_dtype='bfloat16' if gpu != 'A100' else 'fp8_per_tensor'))
        for kind in ('historical', 'mixed', 'settlement'):
            m = deepcopy(self.manifest)
            g = m['gates'][D]
            i, c, s = g['colab_egress']
            i['worker_script_sha256'] = old
            if kind != 'mixed':
                c['worker_script_sha256'] = old
            if kind == 'settlement':
                s['worker_script_sha256'] = ''
            self.reseal(g)
            if kind == 'historical':
                self.assertEqual(w2.validate_manifest(m, REV, self.policy), m)
            else:
                self.reject(m)
        for gate in (w2.T4_GATES[0], w2.T4_GATES[2]):
            for kind in ('legacy', 'settlement', 'cascade', 'rate', 'mixed'):
                m = self.build_t4(initialized=True)
                g = m['gates'][gate]
                i, c, s = g['colab_egress']
                if kind == 'legacy':
                    i['worker_script_sha256'] = c['worker_script_sha256'] = old
                elif kind == 'mixed':
                    c['worker_script_sha256'] = old
                elif kind == 'settlement':
                    s['worker_script_sha256'] = w2.WORKER_SHA
                elif kind == 'rate':
                    s['conservative_rate_mcu_per_hr'] = 1499
                else:
                    for row in (i, c, s):
                        row.pop('gpu_cascade_reason')
                self.reseal(g)
                with self.subTest(gate=gate, kind=kind), self.assertRaises(ValueError):
                    self.check_t4(m)

    def test_t4_cli_collection_and_replay(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(w2, 'head', return_value=REV), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            root = Path(tmp)
            (root / 'colab-leases').mkdir()
            policy = root / 'policy.json'
            policy.write_bytes(encode(self.policy))
            out = root / 'manifest.json'
            gates = deepcopy(self.t4['gates'])
            d, f, s = w2.T4_GATES
            reports = []
            for gate in (d, s):
                g = gates[gate]
                run = root / g['run_id']
                stage = run / '04_proof'
                stage.mkdir(parents=True)
                if gate == d:
                    (run / '01_intake').mkdir()
                    (run / '01_intake/problem.json').write_bytes(encode(dict(run_id=g['run_id'], problem_id=g.pop('problem_id'),
                                                                             challenge_sha256=sha('challenge'))))
                    (run / '05_verify').mkdir()
                    (run / '05_verify/audit-receipt.json').write_bytes(encode(g.pop('audit_receipt')))
                    refusal_file = stage / 'colab_refusals.jsonl'
                    refusal_file.write_bytes(lines(gates[f]))
                    (stage / 'leaf_audits').mkdir()
                else:
                    (stage / '.colab_cu_state.json').write_bytes(encode(g.pop('cu_state')))
                    g.pop('lease_count')
                    g.pop('inflight_session')
                for key in ('run_ledger', 'colab_egress'):
                    (stage / (key + '.jsonl')).write_bytes(lines(g.pop(key)))
                (stage / 'proof_provenance.json').write_bytes(encode(g.pop('proof_envelope')))
                for filename, receipt in g.pop('leaf_audits').items():
                    (stage / 'leaf_audits' / filename).write_bytes(encode(receipt))
                reports.append(encode(g.pop('pipeline_check')['report']))
                (root / (gate + '.json')).write_bytes(encode(dict(git_head_sha=REV, evidence=g)))
            opts = ['--binary', str(self.binary), '--clearance-policy', str(policy)]
            collect = ['--evidence-dir-t4', tmp, '--run-dir', str(root / 'run-live'), '--recovery-run-dir',
                       str(root / 'run-recovery'), '--out', str(out), *opts]
            replay = ['--validate-manifest-t4', str(out), *opts]
            version = self.t4['binary_version'].encode()
            with patch.object(w2, 'STATE', root), patch.object(w2.subprocess, 'check_output', side_effect=[version, *reports]) as cli:
                self.assertEqual(w2.main(collect), 0)
                self.assertEqual([c.args[0][3] for c in cli.call_args_list[1:]], ['5', '4'])
            self.assertEqual(json.loads(out.read_bytes()), self.t4)
            with patch.object(w2.subprocess, 'check_output', return_value=version):
                self.assertEqual(w2.main(replay), 0)
            with patch.object(w2.subprocess, 'check_output', return_value=b'autoresearcher wrong'):
                self.assertNotEqual(w2.main(replay), 0)
            refusal_file.unlink()
            with patch.object(w2.subprocess, 'check_output', side_effect=[version, reports[0]]):
                self.assertNotEqual(w2.main(collect), 0)
            m = deepcopy(self.t4)
            m['gates'][s]['before'] = []
            out.write_bytes(encode(m))
            with patch.object(w2.subprocess, 'check_output', return_value=version):
                self.assertNotEqual(w2.main(replay), 0)

    def reject(self, data):
        with self.assertRaises((ValueError, KeyError, TypeError)):
            w2.validate_manifest(data, REV, self.policy)

    def test_accept_and_recompute(self):
        result = w2.validate_manifest(deepcopy(self.manifest), REV, self.policy)
        self.assertIs(result['passed'], True)
        self.assertEqual(result, self.manifest)
        self.assertEqual(w2.evaluate(self.manifest['gates'], REV, self.policy), self.manifest)

    def test_checkout_compatibility_keeps_wave2_manifest_version_pinned(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(w2, 'ROOT', Path(tmp)):
            worker = Path('scripts/ar-colab-worker.py')
            (w2.ROOT / worker).parent.mkdir()
            (w2.ROOT / worker).write_bytes((ROOT / worker).read_bytes())
            stamp = w2.ROOT / 'VERSION'
            for version in ('0.5.0.dev2', '0.5.0'):
                with self.subTest(checkout=version):
                    stamp.write_text(version + '\n')
                    result = w2.validate_manifest(self.manifest, REV, self.policy)
                    self.assertEqual(result['engine_version'], '0.5.0.dev2')
                    for wrong in ('0.5.0', '0.5.0.dev1', '0.4.1'):
                        with self.assertRaisesRegex(ValueError, 'stale manifest'):
                            w2.validate_manifest(dict(self.manifest, engine_version=wrong), REV, self.policy)
            for version in ('0.5.0.dev1', '0.4.1', '0.5.1'):
                with self.subTest(checkout=version), self.assertRaisesRegex(ValueError, 'stale engine'):
                    stamp.write_text(version + '\n')
                    w2.validate_manifest(self.manifest, REV, self.policy)

    def test_closed_members_and_stale_head(self):
        for path, value in [(('passed',), False), (('passed',), 1), (('extra',), True), (('git_head_sha',), 'd'*40),
                            (('engine_version',), '0.5.0.dev1'), (('gates', 'other'), True), (('gates', A, 'passed'), True)]:
            with self.subTest(path=path):
                m = deepcopy(self.manifest)
                parent = m
                for k in path[:-1]:
                    parent = parent[k]
                parent[path[-1]] = value
                self.reject(m)
        for field in ('passed', 'gates', 'git_head_sha'):
            m = deepcopy(self.manifest)
            del m[field]
            self.reject(m)
        for gate in w2.GATES:
            m = deepcopy(self.manifest)
            del m['gates'][gate]
            self.reject(m)
        for raw in ('{"passed":false,"passed":true}', '{"x":NaN}', '{"gates":{"a":1,"a":1}}'):
            with self.assertRaises(ValueError):
                w2.decode(raw)

    def test_failed_gate_never_masked_by_passed(self):
        cases = [(A, 'colab_subprocess_count', 1), (A, 'critic_calls', False), (A, 'subprocesses', ['lean', 'colab']),
                 (A, 'critic_reviews_dir_absent', False), (B, 'leaked_tokens', 1), (B, 'rounds', []),
                 (B, 'unicode_parity', {}), (B, 'cli_denylist_rejections', {}), (C, 'max_rev', 2),
                 (C, 'resigned_tamper_rejected', False), (C, 'fallback_verdict', 'PASS'), (D, 'json_file_sha256', sha('wrong')),
                 (D, 'lean_source_sha256', sha('wrong')), (D, 'baseline_tactics_verified_failing', ['rfl']), (D, 'command', 'standalone'),
                 (E, 'account_lag', {}), (E, 'matrix', {}), (E, 'tamper_rejections', []), (E, 'recovery', {}), (E, 'watchdog', {})]
        for gate, key, value in cases:
            with self.subTest(gate=gate, key=key):
                m = deepcopy(self.manifest)
                m['gates'][gate][key] = value
                self.reject(m)

    def test_critic_semantics_even_after_resigning(self):
        m = deepcopy(self.manifest)
        item = m['gates'][C]['revisions'][0]
        r, entry = item['review'], item['ledger_entry']
        del r['signature']
        r.update(verdict='INCONCLUSIVE_FALLBACK', findings=[])
        r['signature'] = self.sign('critic-review', r)
        item['file_sha256'] = entry['artifact_sha256'] = sha(r)
        del entry['signature']
        entry['role'] = encode(dict(json.loads(entry['role']), verdict=r['verdict'])).decode()
        entry['signature'] = self.sign('run-ledger', entry)
        self.reject(m)
        m = deepcopy(self.manifest)
        m['gates'][C]['revisions'][1]['ledger_entry']['artifact_sha256'] = sha('changed')
        self.reject(m)

    def test_critic_requires_operator_policy(self):
        for change in ({'model_family_map': {'gpt-6.3-astra': 'google'}}, {'redteam_pubs': {}},
                       {'sweep_pub': base64.b64encode(bytes(32)).decode()}):
            with self.assertRaises(ValueError):
                w2.validate_manifest(self.manifest, REV, dict(self.policy, **change))

    def test_acyclic_vector_matches_go(self):
        d = deepcopy(self.manifest['gates'][D])
        i, c, s = d['colab_egress']
        for row in (i, c, s):
            row.update(run_id='run', session_name='ar-leaf-run00001-call0001', authorization_source='intake_opt_in')
        for row in (i, c):
            row.update(leaf_decl='Solution.Main.t0', node_id='leaf', goal_sha256=digest(b'True'),
                       prompt_sha256=digest(b'{}'), worker_script_sha256=digest(b'print(0)\n'))
        receipt = next(iter(d['leaf_audits'].values()))
        receipt.update(run_id='run', leaf_decl='Solution.Main.t0', node_id='leaf', goal_sha256=digest(b'True'), axioms=[],
                       candidate_sha256=digest(b'trivial'), assembled_file_sha256=digest(b'theorem t0 : True := trivial -- 1\n'))
        c['local_audit_receipt_sha256'] = sha(receipt)
        self.assertEqual(sha(receipt), '81eab8d206675e57f15f778c5ea620491ccd4494914011ebf56c542d5825b100')
        self.assertEqual(sha(i), '8f171cc74ad7a375863d04f17608e169660843fdf3ed74310e83992f63afb504')
        self.assertEqual(w2.event_digest(c), '1fdde069068c397685e2b32cc604d7f9668253b4dc5e91f92a91e6b816facd1e')
        self.assertEqual(w2.event_digest(s), '3717577860b64de36747eb91243b3c8b856945aa2e7134c71b0d95f44fdfa983')

    def test_reject_broken_live_joins(self):
        for case in ('bad_event', 'bad_ledger', 'missing_settlement', 'duplicate', 'zero_charge', 'wrong_cu', 'extra_receipt',
                     'bad_receipt', 'binding', 'only_32b', 'normal_exit', 'sigterm_recovery', 'archival', 'signature', 'spoofed_goal'):
            with self.subTest(case=case):
                m = deepcopy(self.manifest)
                d = m['gates'][D]
                env, log = d['proof_envelope'], d['colab_egress']
                p = env['provenance']
                model = p['open_prover_models'][0]
                if case == 'bad_event':
                    log[1]['elapsed_ms'] += 1
                elif case == 'bad_ledger':
                    entry = d['run_ledger'][-1]
                    del entry['signature']
                    entry['artifact_sha256'] = sha('other')
                    entry['signature'] = self.sign('run-ledger', entry)
                    p['ledger_head_sha256'] = sha(entry)
                elif case == 'missing_settlement':
                    log.pop()
                elif case == 'duplicate':
                    log.append(log[-1])
                elif case == 'zero_charge':
                    log[-1]['session_cu_milli'] = 0
                    log[-1]['egress_event_sha256'] = w2.event_digest(log[-1])
                elif case == 'wrong_cu':
                    model.update(cumulative_cu_milli=52, cumulative_cu=0.052)
                elif case == 'extra_receipt':
                    d['leaf_audits'][sha('extra')+'.json'] = {}
                elif case == 'bad_receipt':
                    next(iter(d['leaf_audits'].values()))['isolated_passed'] = False
                elif case == 'binding':
                    model['verified_leaf_bindings'][0]['candidate_sha256'] = sha('forged')
                elif case == 'only_32b':
                    model.update(gpu='H100', model_id='Goedel-LM/Goedel-Prover-V2-32B', model_revision_sha='851bf85d329b0f819e1a44db30e05d16e07d15c0')
                elif case in ('normal_exit', 'sigterm_recovery'):
                    d['sessions'][case]['orphan_sessions'] = 1
                elif case == 'archival':
                    d['pipeline_check']['report']['mode'] = 'archival'
                elif case == 'spoofed_goal':
                    model['verified_leaf_bindings'][0]['goal_sha256'] = sha('other')
                p['colab_egress_sha256'] = digest(lines(log))
                env['signature'] = self.sign('proof-meta', p) if case != 'signature' else base64.b64encode(bytes(64)).decode()
                d['pipeline_check']['proof_envelope_sha256'] = sha(env)
                self.reject(m)

    def test_reject_matrix_lag_and_archive_drift(self):
        for change in (lambda g: g['account_lag'].pop('run_c'),
                       lambda g: g['account_lag']['run_c'].update(reserve_rejected=False),
                       lambda g: g['account_lag']['run_c'].update(start_sec=350),
                       lambda g: g['account_lag']['run_b'].update(unbilled_mcu=0),
                       lambda g: g['recovery'].update(model_launches=1),
                       lambda g: g['recovery'].update(admission_age_hours=23),
                       lambda g: g['recovery'].update(duplicate_terminals=1),
                       lambda g: g['matrix']['MOONSHOT'].update(pc_clean=['google', 'anthropic']),
                       lambda g: g['v2_import'].update(destination_attempts=1),
                       lambda g: g['venv_pytest'].update(skipped=1),
                       lambda g: g['range_hygiene'].update(violations=1),
                       lambda g: g['archival_replay'][0].update(tree_sha256_after=sha('changed')),
                       lambda g: g['archival_replay'][0].update(passed=False),
                       lambda g: g['archival_replay'][1].update(run_id='BTN-STD-1'),
                       lambda g: g['archival_replay'].pop()):
            m = deepcopy(self.manifest)
            change(m['gates'][E])
            self.reject(m)

    def test_archival_stage_floor_only_relaxes_moonshot(self):
        m = deepcopy(self.manifest)
        run = next(r for r in m['gates'][E]['archival_replay'] if r['run_id'] == 'moonshot-tuza-1981')
        run['through_stage'] = 3
        self.assertIs(w2.validate_manifest(m, REV, self.policy)['passed'], True)
        for run_id, stage in (('moonshot-tuza-1981', 2), ('BTN-STD-1', 3)):
            m = deepcopy(self.manifest)
            run = next(r for r in m['gates'][E]['archival_replay'] if r['run_id'] == run_id)
            run['through_stage'] = stage
            self.reject(m)

    def test_cli_collect_replay_and_refuse_corrupt_files(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(w2, 'head', return_value=REV), \
                contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            root = Path(tmp)
            policy = root / 'policy.json'
            policy.write_bytes(encode(self.policy))
            out = root / 'out.json'
            stage = root / 'live/04_proof'
            (stage/'leaf_audits').mkdir(parents=True)
            gates = deepcopy(self.manifest['gates'])
            d = gates[D]
            (stage/'proof_provenance.json').write_bytes(encode(d.pop('proof_envelope')))
            for key in ('colab_egress', 'run_ledger'):
                (stage/(key+'.jsonl')).write_bytes(lines(d.pop(key)))
            for name, receipt in d.pop('leaf_audits').items():
                (stage/'leaf_audits'/name).write_bytes(encode(receipt))
            report = d.pop('pipeline_check')['report']
            for k, gate in gates.items():
                (root/(k+'.json')).write_bytes(encode(dict(git_head_sha=REV, evidence=gate)))
            collect = ['--evidence-dir', tmp, '--out', str(out), '--clearance-policy', str(policy)]
            replay = ['--validate-manifest', str(out), '--clearance-policy', str(policy)]
            with patch.object(w2.subprocess, 'check_output', side_effect=[f'autoresearcher 0.5.0.dev2 ({REV})'.encode(), encode(report)]) as cli:
                self.assertEqual(w2.main(collect), 0)
                self.assertEqual(cli.call_args.args[0][1:4], ['pipeline-check', '--through-stage', '5'])
            self.assertEqual(json.loads(out.read_bytes()), self.manifest)
            self.assertEqual(w2.main(replay), 0)
            (stage/'run_ledger.jsonl').write_bytes(b'{}')
            self.assertNotEqual(w2.main(collect), 0)
            out.write_bytes(b'{"passed":true,"passed":true}')
            self.assertNotEqual(w2.main(replay), 0)


if __name__ == '__main__':
    unittest.main()
