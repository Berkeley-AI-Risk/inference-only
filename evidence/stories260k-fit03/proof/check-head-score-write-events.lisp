(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-score-slot-writes-its-indexed-mac-word
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-head-score-slot-p env) (member-equal plane '(0 1))
                        (unsigned-byte-p 9 index) (unsigned-byte-p 40 mac)
                        (equal (svex-eval (ts-head-score-index-form) env) index)
                        (equal (svex-eval (ts-head-score-mac-form) env) mac))
                   (and (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                        (equal (svex-eval (ts-head-score-word-form "head_score" 40) env) mac)
                        (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                        (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 index))
                        (equal (svex-eval (ts-sampler-write-data-form plane) env)
                               (if (equal plane 0) (4vec-part-select 0 32 mac) (4vec-part-select 32 8 mac))))))
  (equal (getpropc 'ts-head-score-slot-updates-the-retained-signed-maximum
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-row-edge-env rst rx prior))
                (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
            (implies (and (bitp rst) (bitp rx) (ts-control-live-phase-p 0 nil env) (ts-head-score-slot-p env)
                          (unsigned-byte-p 9 index) (unsigned-byte-p 40 mac)
                          (equal (svex-eval (ts-head-score-index-form) env) index)
                          (equal (svex-eval (ts-head-score-mac-form) env) mac)
                          (or (equal index 0)
                              (and (unsigned-byte-p 40 best)
                                   (equal (svex-eval (ts-score-path-best-form) env) best))))
                     (equal (svex-eval (ts-score-path-best-form) after)
                            (if (or (equal index 0) (< (logext 40 best) (logext 40 mac))) mac best)))))
  (equal (getpropc 'ts-head-score-retained-mac-is-the-addressed-score-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-head-score-retained-row-p write-pins gap read-pins prior row mac)
                   (equal (ts-score-path-ram-row row (ts-row-replay (cons write-pins gap) prior)) mac)))
  (not (global-val 'acl2::skip-proofs-seen (w state)))
  (not (global-val 'acl2::redef-seen (w state)))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-score-write-events-match)
