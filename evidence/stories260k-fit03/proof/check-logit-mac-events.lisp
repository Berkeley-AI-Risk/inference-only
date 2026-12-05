(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-logit-memory-lane-is-its-last-physical-write
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 probe) (unsigned-byte-p 5 off)
                        (ts-logit-ready-write-edges-p plane history prior))
                   (equal (ts-logit-memory-lane plane probe off (ts-row-replay history prior))
                          (ts-logit-last-written-lane plane probe off history prior
                                                      (ts-logit-memory-lane plane probe off prior)))))
  (equal (getpropc 'ts-logit-mac-accumulator-lane-comes-from-its-last-physical-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((before (ts-row-replay prefix prior))
                 (read-env (ts-row-edge-env rst rx before))
                 (after-read (ts-row-state-after before (list rst rx)))
                 (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
                 (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
                 (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
                 (after-issue (ts-row-state-after after-hold (list issue-rst issue-rx)))
                 (acc (s14-public-register-key '("core" . "accumulator")))
                 (plane (ts-sampler-row-bit-plane bit))
                 (off (ts-sampler-row-bit-offset bit))
                 (row (svex-eval (ts-head-clock-field :row) read-env)))
            (implies (and (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx) (bitp issue-rst) (bitp issue-rx)
                          (natp bit) (< bit 40)
                          (ts-head-clock-live-mac-p read-env)
                          (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                          (ts-head-clock-live-mac-p hold-env)
                          (ts-head-clock-live-mac-p issue-env)
                          (unsigned-byte-p 40 (svex-eval (ts-logit-physical-output) issue-env))
                          (ts-logit-ready-write-edges-p plane prefix prior))
                     (equal (4vec-part-select bit 1 (4vec-concat 64 (svex-env-lookup acc after-issue) 0))
                            (ts-logit-last-written-lane plane row off prefix prior
                                                        (ts-logit-memory-lane plane row off prior))))))
  (not (global-val 'acl2::skip-proofs-seen (w state)))
  (not (global-val 'acl2::redef-seen (w state)))))

(in-package "ACL2")
(value-triple :sampled-fitted-logit-mac-events-match)
