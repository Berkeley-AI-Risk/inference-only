"""Controls for common-workload eligibility and elapsed-time accounting."""
import copy
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('common_speed', Path(__file__).with_name('fpga_speed_benchmark.py'))
bench = importlib.util.module_from_spec(spec);spec.loader.exec_module(bench)


class CommonSpeedTests(unittest.TestCase):
    def make_trial(self, spacing=1, **kwargs):
        values = dict(prompt=[378], tokens=list(range(128)), expected=list(range(128)),
                      arrivals=[i*spacing for i in range(128)], cached_commands=[0.5]*127,
                      first_step=10, identity={'image':'fixed','clock_mhz':25})
        values.update(kwargs)
        return bench.trial(**values)

    def test_host_gaps_are_included_in_headline(self):
        row = bench.pool([self.make_trial(), self.make_trial()])
        self.assertEqual(row['cached_tokens_per_second'], 1)
        self.assertEqual(row['command_only_diagnostic_tokens_per_second'], 2)
        self.assertEqual(row['counted_cached_outputs'], 254)

    def test_pool_elapsed_time_instead_of_averaging_rates(self):
        result = bench.pool([self.make_trial(), self.make_trial(2)])
        self.assertAlmostEqual(result['cached_tokens_per_second'], 254/381)
        self.assertNotEqual(result['cached_tokens_per_second'], (1+0.5)/2)

    def sampled_trial(self, **kwargs):
        values=dict(profile='seeded-temperature1',decoding='seeded-sampling',temperature=1,
                    seed='0x'+'1'*32)
        values.update(kwargs)
        return self.make_trial(**values)

    def test_declared_temperature1_uses_same_elapsed_time_accounting(self):
        a=self.sampled_trial();b=self.sampled_trial(spacing=2)
        self.assertFalse(a['greedy'])
        self.assertEqual(a['temperature'],1)
        self.assertAlmostEqual(bench.pool([a,b])['cached_tokens_per_second'],254/381)

    def test_mixed_greedy_sampled_trials_and_mixed_seeds_rejected(self):
        for pair in ([self.make_trial(),self.sampled_trial()],
                     [self.sampled_trial(),self.sampled_trial(seed='0x'+'2'*32)]):
            with self.assertRaises(ValueError):bench.pool(pair)

    def sampled_recorded_fixture(self):
        selection=json.loads((ROOT/bench.SELECTION).read_text())
        row=next(r for r in selection['rows'] if r.get('decoding')=='seeded-sampling')
        return copy.deepcopy(row),bench.read_sources(ROOT,selection)

    def test_temperature0_capture_cannot_be_relabelled_as_sampling(self):
        row,sources=self.sampled_recorded_fixture()
        row['cases']=[name.replace('-t2-','-t0-') for name in row['cases']]
        with self.assertRaisesRegex(ValueError,'temperature-1 trials'):
            bench.verify_sampled_wire(ROOT,row,sources)

    def test_sampled_golden_must_match_actual_wire_seed(self):
        row,sources=self.sampled_recorded_fixture()
        sources[row['reference_source']]=dict(sources[row['reference_source']],seed='0x'+'0'*32)
        with self.assertRaisesRegex(ValueError,'sampling temperature or seed'):
            bench.verify_sampled_wire(ROOT,row,sources)

    def test_sampled_trial_requires_temperature1_numerical_reference(self):
        row,sources=self.sampled_recorded_fixture()
        sources[row['reference_source']]=dict(sources[row['reference_source']],temperature='0')
        with self.assertRaisesRegex(ValueError,'numerical reference'):
            bench.selected_trials(row,sources,[])

    def test_excludes_first_output_and_timestamp_origin(self):
        a = self.make_trial()
        b = self.make_trial(arrivals=[1000+i for i in range(128)], first_step=999)
        self.assertEqual(a['cached_host_seconds'], b['cached_host_seconds'])
        self.assertNotEqual(a['first_step_seconds'], b['first_step_seconds'])

    def test_three_output_replay_cannot_count_as_128(self):
        with self.assertRaisesRegex(ValueError, '128 outputs'):
            self.make_trial(tokens=[1,2,3], expected=[1,2,3], arrivals=[0,1,2], cached_commands=[0.5,0.5])

    def test_same_capture_cannot_count_as_two_repetitions(self):
        a=self.make_trial(capture_sha256='a'*64)
        with self.assertRaisesRegex(ValueError, 'cannot count twice'):bench.pool([a,a])

    def test_missing_second_trial_rejected(self):
        with self.assertRaisesRegex(ValueError, 'two complete'):
            bench.pool([self.make_trial()])

    def test_pending_moe_board_latency_cannot_supply_common_trials(self):
        selection=json.loads((ROOT/bench.SELECTION).read_text())
        row=copy.deepcopy(next(r for r in selection['rows'] if r['id']=='tlm26-moe'))
        row.update(format='pending',cases=[])
        sources=bench.read_sources(ROOT,selection)
        self.assertEqual(bench.selected_trials(row,sources,[]),[])
        row['cases']=['24_generated_steps']
        with self.assertRaisesRegex(ValueError,'Pending row'):
            bench.selected_trials(row,sources,[])

    def test_longer_prompt_sampling_early_stop_and_teacher_forcing_rejected(self):
        for values in ({'prompt':[1,2]}, {'temperature':1}, {'decoding':'sample'},
                       {'clear_before':False}, {'stop_at_eos':True}, {'feedback_dependent':False}):
            with self.subTest(values=values), self.assertRaises(ValueError):self.make_trial(**values)

    def test_raw_rx_and_command_duration_cannot_replace_caller_timestamps(self):
        for boundary in ('raw_rx', 'command_only'):
            with self.subTest(boundary=boundary), self.assertRaisesRegex(ValueError, 'boundary'):
                self.make_trial(boundary=boundary)

    def test_nonmonotonic_or_nonfinite_time_rejected(self):
        for value in (0, -1, float('nan'), float('inf')):
            arrivals=list(range(128));arrivals[1]=value
            with self.subTest(value=value), self.assertRaises(ValueError):self.make_trial(arrivals=arrivals)

    def test_wrong_reference_output_rejected(self):
        tokens=list(range(128));tokens[-1]+=1
        with self.assertRaisesRegex(ValueError, 'reference'):self.make_trial(tokens=tokens)

    def test_mixed_model_image_or_prompt_rejected(self):
        for second in (self.make_trial(identity={'image':'different','clock_mhz':25}), self.make_trial(prompt=[379])):
            with self.assertRaises(ValueError):bench.pool([self.make_trial(),second])

    def test_short_qwen_replay_is_rejected(self):
        name = 'short-replay'
        identity = {'model_image_sha256': 'a' * 64, 'checkpoint_sha256': 'b' * 64}
        case = {'name': name, 'prompt_tokens': [9707], 'expected_tokens': [1, 2, 3],
                'raw_capture_sha256': 'c' * 64,
                'rows': [{'index': i, 'token': i + 1, 'generation_elapsed_ns': (i+1)*1000,
                          'step_ns': 1000} for i in range(3)]}
        data = {'image_sha256': identity['model_image_sha256'],
                'checkpoint_sha256': identity['checkpoint_sha256'], 'campaigns': [{'cases': [case]}]}
        row = {'format': 'qwen_rows', 'source': name, 'cases': [name],
               'prompt_tokens': [9707], 'identity': identity}
        with self.assertRaisesRegex(ValueError, '128 outputs'):
            bench.selected_trials(row, {name: data}, [])

    def canonical_fixture(self):
        identity={'model_image_sha256':'a'*64,'core_clock_mhz':100}
        source={'schema':'fpga-common-speed-capture-v1','protocol':'greedy-one-token-128-host-v1',
                'timestamp_boundary':bench.BOUNDARY,'identity':identity,'cases':[]}
        for i in range(2):
            source['cases'].append({'name':str(i),'prompt_tokens':[9707],
                'generated_tokens':list(range(128)),'expected_tokens':list(range(128)),
                'reply_elapsed_seconds':list(range(128)),'cached_command_seconds':[0.5]*127,
                'first_step_seconds':10,'decoding':'greedy','temperature':0,'clear_before':True,
                'stop_at_eos':False,'feedback_dependent':True,'raw_capture_sha256':str(i)*64})
        row={'format':'canonical','source':'capture.json','identity':identity,
             'cases':['0','1'],'prompt_tokens':[9707]}
        return row,source

    def test_complete_canonical_pair_uses_selected_prompt_and_capture_identities(self):
        row,source=self.canonical_fixture()
        result=bench.pool(bench.selected_trials(row,{'capture.json':source},[]))
        self.assertEqual(result['cached_tokens_per_second'],1)

    def test_canonical_pair_with_same_wrong_single_token_prompt_rejected(self):
        row,source=self.canonical_fixture()
        for case in source['cases']:case['prompt_tokens']=[1]
        with self.assertRaisesRegex(ValueError,'Canonical prompt'):
            bench.selected_trials(row,{'capture.json':source},[])

    def test_canonical_pair_without_raw_capture_identity_rejected(self):
        row,source=self.canonical_fixture()
        source['cases'][0]['raw_capture_sha256']=None
        with self.assertRaisesRegex(ValueError,'raw capture identity'):
            bench.selected_trials(row,{'capture.json':source},[])

    def qwen_recorded_review(self, model='qwen3-1.7b'):
        selection=json.loads((ROOT/bench.SELECTION).read_text())
        row=next(x for x in selection['rows'] if x['id']==model)
        sources=bench.read_sources(ROOT,selection)
        spec=importlib.util.spec_from_file_location('qwen_raw',ROOT/'tools/qwen_common_speed_evidence.py')
        verifier=importlib.util.module_from_spec(spec);spec.loader.exec_module(verifier)
        return verifier,row,sources[row['source']],sources[row['evidence_review']]

    def test_recorded_qwen_raw_timestamps_cannot_be_replaced(self):
        verifier,row,capture,review=self.qwen_recorded_review()
        capture=copy.deepcopy(capture)
        capture['cases'][0]['reply_elapsed_seconds'][1]+=0.00001
        with self.assertRaisesRegex(ValueError,'raw/canonical timings'):
            verifier.verify(ROOT,row,capture,review)

    def test_recorded_qwen_reference_cannot_be_replaced_with_self_agreement(self):
        verifier,row,capture,review=self.qwen_recorded_review()
        capture=copy.deepcopy(capture)
        for field in ('generated_tokens','expected_tokens'):capture['cases'][0][field][1]+=1
        with self.assertRaisesRegex(ValueError,'raw/reference token'):
            verifier.verify(ROOT,row,capture,review)

    def test_recorded_qwen_loaded_image_is_required(self):
        verifier,row,capture,review=self.qwen_recorded_review()
        row,capture=copy.deepcopy(row),copy.deepcopy(capture)
        row['identity']['fpga_image_global_id']=capture['identity']['fpga_image_global_id']='agfi-'+'0'*17
        with self.assertRaisesRegex(ValueError,'Published Qwen image differs'):
            verifier.verify(ROOT,row,capture,review)

    def test_recorded_qwen_cpu_completion_cannot_be_omitted(self):
        for model in ('qwen3-1.7b', 'qwen3-1.7b-protected'):
            verifier, row, capture, review = self.qwen_recorded_review(model)
            for key in ('reference_stdout', 'reference_exit'):
                incomplete = dict(review)
                incomplete.pop(key)
                with self.subTest(model=model, key=key), self.assertRaisesRegex(ValueError, 'numerical completion'):
                    verifier.verify(ROOT, row, capture, incomplete)

    def test_changed_source_identity_rejected(self):
        selection=json.loads((ROOT/bench.SELECTION).read_text())
        name=next(iter(selection['sources']))
        selection['sources'][name]['sha256']='0'*64
        with self.assertRaisesRegex(ValueError, 'Changed benchmark source'):
            bench.read_sources(ROOT,selection)

    def signed_update_recorded_case(self):
        root=ROOT/'demos/simplestories-v2-5m/variants/signed-update/tang'
        spec=importlib.util.spec_from_file_location('signed_raw',root/'tools/check_common_speed.py')
        verifier=importlib.util.module_from_spec(spec);spec.loader.exec_module(verifier)
        capture=root/'evidence/common-speed-20261103'
        case=json.loads((capture/'FINISHED.json').read_text())['cases'][0]
        raw=json.loads((capture/case['raw_capture']).read_text())
        reference=json.loads((capture/'reference.json').read_text())['generated_tokens']
        return verifier,case,raw,reference

    def test_signed_update_caller_timestamps_match_raw_capture(self):
        verifier,case,raw,reference=self.signed_update_recorded_case()
        case['reply_elapsed_seconds'][10]+=0.001
        with self.assertRaisesRegex(ValueError,'caller timestamps'):
            verifier.verify_case(case,raw,reference)

    def test_signed_update_self_agreement_cannot_replace_reference(self):
        verifier,case,raw,reference=self.signed_update_recorded_case()
        for key in ('generated_tokens','expected_tokens'):case[key][0]^=1
        with self.assertRaisesRegex(ValueError,'reference IDs'):
            verifier.verify_case(case,raw,reference)

    def test_protected_seeded_rate_and_wire_are_checked_separately(self):
        selection = json.loads((ROOT / bench.SELECTION).read_text())
        row = next(r for r in selection['rows'] if r['id'] == 'simplestories-protected-seeded-sampling')
        sources = bench.read_sources(ROOT, selection)
        rate = bench.pool(bench.seeded_uart_trials(ROOT, row, sources))
        self.assertEqual(rate['counted_cached_outputs'], 254)
        self.assertEqual(f"{rate['cached_tokens_per_second']:.5f}", '7.03152')
        capture = copy.deepcopy(sources[row['source']])
        previous, current = capture['trials']['trial_2'][2:4]
        current['rx'] = previous['rx']
        sources[row['source']] = capture
        with self.assertRaisesRegex(ValueError, 'Changed seeded UART reply'):
            bench.seeded_uart_trials(ROOT, row, sources)


    def test_five_layer_display_uses_the_validated_release_boundary(self):
        selection = json.loads((ROOT / bench.SELECTION).read_text())
        row = next(row for row in selection['rows'] if row['id'] == bench.TLM26_FIVE_LAYER)
        sources = bench.read_sources(ROOT, selection)
        trials = bench.tlm26_uart_trials(ROOT, row, sources)
        self.assertEqual({trial['timestamp_boundary'] for trial in trials}, {bench.BOUNDARY})
        rate = bench.pool(trials)
        self.assertEqual(rate['counted_cached_outputs'], 254)
        self.assertAlmostEqual(rate['cached_tokens_per_second'], 10.7111103907, places=9)
        with self.assertRaisesRegex(ValueError, 'Mixed boundaries'):
            bench.pool(trials, boundary='complete_uart_frame_receipt')
        changed = copy.deepcopy(sources[row['source']])
        changed['trials'][0][2]['rx'] = changed['trials'][0][3]['rx']
        sources[row['source']] = changed
        with self.assertRaisesRegex(ValueError, 'Unexpected command, token or CRC'):
            bench.tlm26_uart_trials(ROOT, row, sources)

    def test_five_layer_rejects_missing_checked_trial_and_reversed_timestamps(self):
        selection = json.loads((ROOT / bench.SELECTION).read_text())
        row = next(row for row in selection['rows'] if row['id'] == bench.TLM26_FIVE_LAYER)
        for change, message in (('missing', 'Expected two independent'),
                                ('reversed', 'Invalid frame and validation timing')):
            with self.subTest(change=change):
                sources = bench.read_sources(ROOT, selection)
                capture = copy.deepcopy(sources[row['source']])
                if change == 'missing':
                    capture['trials'].pop()
                else:
                    frame = capture['trials'][0][2]
                    frame['validated_ns'] = frame['complete_frame_ns'] - 1
                sources[row['source']] = capture
                with self.assertRaisesRegex(ValueError, message):
                    bench.tlm26_uart_trials(ROOT, row, sources)

    def test_saved_results_and_overview_use_same_accounting(self):
        result=bench.calculate(ROOT)
        self.assertEqual(result,json.loads((ROOT/bench.RESULTS).read_text()))
        text=(ROOT/'README.md').read_text()
        tables = bench.model_tables(result)
        self.assertEqual([t.splitlines()[0] for t in tables], [
            '## 2. SimpleStories-V2-5M',
            '## 3. TLM26 (top-2-of-8 MoE) on Tang Mega 138K',
            '## 4. Qwen3-1.7B on AWS F2',
        ])
        self.assertEqual([len(t.splitlines()[4:]) for t in tables], [9, 2, 2])
        self.assertEqual(text.count(bench.START), len(tables))
        self.assertEqual(text.count(bench.END), len(tables))
        actual = [part.split(bench.END, 1)[0].strip() for part in text.split(bench.START)[1:]]
        self.assertEqual(actual, tables)
        for table in tables:
            self.assertIn('| Cached tokens/s | Cached tokens/s/MHz |', table)
            for row in table.splitlines()[4:]:
                release_cell = row.split('|')[-2].strip()
                self.assertRegex(release_cell, r'^\[(Runnable (?:release|prototype|token-ID demonstration)|Board measured)\]\(')
                destination = release_cell.split('](', 1)[1].split(')', 1)[0]
                self.assertTrue((ROOT / destination.split('#', 1)[0]).is_file(), destination)
        self.assertIn('Release or evidence', tables[1])
        self.assertIn('| On-chip scratch RAM | 50 | 9.08 | 0.182 | [Runnable release]', tables[1])
        self.assertIn('| Authenticated in external DDR (all five layers) | 50 | 10.71 | 0.214 | [Runnable release]', tables[1])
        self.assertIn('[Held control]', tables[1])
        self.assertIn('| F-AWIC, protected K/V (reset-guarded greedy) | Authenticated in external DDR | 25 | 7.05 | 0.282 |', tables[0])
        self.assertIn('| F-AWIC, protected K/V and seeded sampling (temperature 1) | '
                      'Authenticated in external DDR | 25 | 7.03 | 0.281 |', tables[0])
        self.assertIn('| AWS F2 | S-AWIC, signed updates and periodic reauthorization (greedy) | '
                      'Protected K/V | 75 | 10.83 | 0.144 | [Board measured]', tables[0])
        rates = {r['id']: round(r['rate']['cached_tokens_per_second'], 2)
                 for r in result['rows'] if r['id'].startswith('qwen')}
        self.assertEqual(rates, {'qwen3-1.7b': 9.01, 'qwen3-1.7b-protected': 7.19})

    def test_guarded_seeded_f2_capture(self):
        selection = json.loads((ROOT / bench.SELECTION).read_text())
        pins = selection['sources']
        sources = bench.read_sources(ROOT, selection)
        capture = bench.SEEDED_F2_CAPTURE
        row = bench.seeded_f2_row(sources, pins)
        self.assertAlmostEqual(row['rate']['cached_tokens_per_second'], 10.793854, places=6)
        self.assertEqual(row['rate']['counted_cached_outputs'], 254)
        for arm, field in [(0, 'checked_elapsed_ns'), (1, 'tokens'), (2, 'tokens')]:
            with self.subTest(arm=arm, field=field):
                bad = copy.deepcopy(sources[capture])
                values = bad['trials'][arm][field]
                values[1] = values[0]
                with self.assertRaises(ValueError):
                    bench.seeded_f2_row({**sources, capture: bad}, pins)

    def test_f2_utc_rate_and_invalid_reply_evidence(self):
        selection = json.loads((ROOT / bench.SELECTION).read_text())
        sources = bench.read_sources(ROOT, selection)
        reference = sources[bench.MODEL + '/tests/reference-cases.json']['around128']
        row = bench.combined_f2_utc_row(sources, reference)
        self.assertEqual(row['trial_cached_seconds'], [11.726785, 11.719233])
        self.assertAlmostEqual(row['rate']['cached_tokens_per_second'], 254 / 23.446018)
        self.assertEqual(row['clock'], 'host_utc')
        path = bench.F2_EVIDENCE + '/around128-reply-times.json'
        for field in ('utc', 'command_id', 'token'):
            with self.subTest(field=field):
                changed = copy.deepcopy(sources[path])
                replies = changed['trials'][1]['replies']
                replies[1][field] = replies[0][field]
                with self.assertRaises(ValueError):
                    bench.combined_f2_utc_row({**sources, path: changed}, reference)


if __name__=='__main__':unittest.main()
