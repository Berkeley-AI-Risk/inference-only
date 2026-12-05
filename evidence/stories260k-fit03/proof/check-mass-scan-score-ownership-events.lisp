(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-mass-scan-gap-between-head-write-and-read-leaves-the-row-intact
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 head-pins prior))
                (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
                (clock (ts-mass-scan-head-score-clock row))
                (after-write (ts-head-arithmetic-slot-state (1+ clock) head-pins prior))
                (gap (ts-mass-scan-head-to-read-gap row head-pins mass-pins)))
           (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0)
                         (unsigned-byte-p 9 row) (< (* 4 row) (len mass-pins))
                         (ts-head-clock-uncanceled-window-p mass-pins entry 0) (member-equal plane '(0 1)))
                    (and (ts-row-ready-writes plane gap after-write)
                         (ts-sampler-row-untouched-p plane row gap after-write)))))
  (equal (getpropc 'ts-mass-scan-each-first-read-uses-this-steps-trained-score
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prior (ts-row-replay clears frame))
                (first (ts-head-arithmetic-slot-env 0 head-pins prior))
                (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
                (read-state (ts-head-arithmetic-slot-state (* 4 row) mass-pins entry)))
           (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                         (equal (svex-eval (ts-control-phase-form) first) 0)
                         (unsigned-byte-p 9 row) (< (* 4 row) (len mass-pins))
                         (ts-head-clock-uncanceled-window-p mass-pins entry 0))
                    (equal (ts-score-path-ram-row row read-state)
                           (loghead 40 (ts-head-logit-model-row-dot 64 row 0 frame))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-mass-scan-score-ownership-events-match)
