(in-package "SV")

(include-book "embedding-tied-header-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tied-header-guard-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-tied-header-guard-fsm-output-map))) (nth k outs)))

(defund fq468-tied-header-consumer-pin (name k outs)
  (lhs-eval-zx (cadr (hons-get name (fq468-embedding-raw-edge-fsm-output-map))) (nth k outs)))

(defund fq468-tied-header-select-sample (lane lanes k envs outs)
  (and (fq468-clock (fq468-tied-header-storage-fsm-constraints) k envs outs)
       (equal (fq468-tied-header-pin 'lane-seen k outs) lane)
       (equal (fq468-tied-header-pin 'lanes-seen k outs) lanes)
       (equal (fq468-tied-header-pin 'header-valid-seen k outs) 1)
       (fq468-tied-header-packed-arrays-defined k outs)))

(defund fq468-tied-header-consumer-clock (token k envs outs)
  (let* ((group (logtail 6 token))
         (lanes (if (equal group 62) 51 64)))
    (and (fq468-clock (fq468-embedding-raw-edge-fsm-constraints) k envs outs)
         (fq468-clock (fq468-tied-header-guard-fsm-constraints) k envs outs)
         (fq468-tied-header-select-sample (loghead 6 token) lanes k envs outs)
         (equal (fq468-tied-header-guard-pin 'token-seen k outs) token)
         (equal (fq468-tied-header-guard-pin 'token-group-seen k outs) group)
         (equal (fq468-tied-header-guard-pin 'group-seen k outs) group)
         (equal (fq468-tied-header-guard-pin 'lanes-seen k outs) lanes)
         (equal (fq468-tied-header-guard-pin 'layer-seen k outs) 7)
         (equal (fq468-tied-header-guard-pin 'job-seen k outs) 7)
         (equal (fq468-tied-header-guard-pin 'reader-phase-seen k outs) 3)
         (equal (fq468-tied-header-guard-pin 'reader-fail-seen k outs) 0)
         (equal (fq468-tied-header-guard-pin 'reader-meta-fail-seen k outs) 0)
         (equal (fq468-tied-header-guard-pin 'reader-upstream-seen k outs) 0)
         (equal (fq468-tied-header-guard-pin 'layer-registered-seen k outs) 7)
         (equal (fq468-tied-header-guard-pin 'job-registered-seen k outs) 7)
         (equal (fq468-tied-header-guard-pin 'group-registered-seen k outs) group)
         (equal (fq468-tied-header-consumer-pin 'phase-seen k outs) 2)
         (equal (fq468-tied-header-consumer-pin 'reset-seen k outs) 1)
         (equal (fq468-tied-header-consumer-pin 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-tied-header-consumer-pin 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-tied-header-consumer-pin 'start-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'failed-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'fail-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'group-fault-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'norm-fault-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'upstream-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'fault-seen k outs) 0)
         (equal (fq468-tied-header-consumer-pin 'clear-seen k outs) 0))))

(local (defthm fq468-tied-header-consumer-uses-the-selected-fields-and-guard
  (and (equal (fq468-tied-header-guard-pin 'exponent-seen k outs) (fq468-tied-header-pin 'selected-exponent k outs))
       (equal (fq468-tied-header-guard-pin 'multiplier-seen k outs) (fq468-tied-header-pin 'selected-multiplier k outs))
       (equal (fq468-tied-header-consumer-pin 'header-exponent-seen k outs) (fq468-tied-header-pin 'selected-exponent k outs))
       (equal (fq468-tied-header-consumer-pin 'header-multiplier-seen k outs) (fq468-tied-header-pin 'selected-multiplier k outs))
       (equal (fq468-tied-header-consumer-pin 'header-valid-seen k outs) (fq468-tied-header-pin 'header-valid-seen k outs))
       (equal (fq468-tied-header-consumer-pin 'header-legal-seen k outs) (fq468-tied-header-guard-pin 'legal k outs))
       (equal (fq468-tied-header-consumer-pin 'header-ready-seen k outs) (fq468-tied-header-guard-pin 'ready k outs))
       (equal (fq468-tied-header-guard-pin 'phase-seen k outs) (fq468-tied-header-consumer-pin 'phase-seen k outs))
       (equal (fq468-tied-header-guard-pin 'lane-seen k outs) (fq468-tied-header-pin 'lane-seen k outs))
       (equal (fq468-tied-header-guard-pin 'lanes-registered-seen k outs) (fq468-tied-header-pin 'lanes-seen k outs))
       (equal (fq468-tied-header-guard-pin 'header-valid-seen k outs) (fq468-tied-header-pin 'header-valid-seen k outs))
       (equal (fq468-tied-header-guard-pin 'exponent-ram-seen k outs) (fq468-tied-header-pin 'exponent-ram-seen k outs))
       (equal (fq468-tied-header-guard-pin 'multiplier-ram-seen k outs) (fq468-tied-header-pin 'multiplier-ram-seen k outs))
       (equal (fq468-tied-header-guard-pin 'fail-seen k outs) (fq468-tied-header-consumer-pin 'fail-seen k outs))
       (equal (fq468-tied-header-guard-pin 'group-fault-seen k outs) (fq468-tied-header-consumer-pin 'group-fault-seen k outs))
       (equal (fq468-tied-header-guard-pin 'norm-fault-seen k outs) (fq468-tied-header-consumer-pin 'norm-fault-seen k outs))
       (equal (fq468-tied-header-guard-pin 'upstream-seen k outs) (fq468-tied-header-consumer-pin 'upstream-seen k outs))
       (equal (fq468-tied-header-guard-pin 'clear-seen k outs) (fq468-tied-header-consumer-pin 'clear-seen k outs))
       (equal (fq468-tied-header-guard-pin 'failed-seen k outs) (fq468-tied-header-consumer-pin 'failed-seen k outs)))
  :hints (("Goal" :in-theory (e/d (fq468-tied-header-guard-pin fq468-tied-header-consumer-pin fq468-tied-header-pin
                                  fq468-tied-header-storage-fsm-output-map fq468-tied-header-guard-fsm-output-map
                                  fq468-embedding-raw-edge-fsm-output-map)
                                 (lhs-eval-zx nth))))))

(local (defthm fq468-tied-header-first-sample-has-no-overrides
  (implies (and (natp k) (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil)))
           (and (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
                (svex-envlists-ovtestsimilar (list (nth k envs)) '(nil))))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))
  :rule-classes nil))

(local (defthm fq468-tied-header-acceptance-clock-indices
  (implies (natp k)
           (and (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

; The pinned-field bounds expand the same concrete image as the storage proof.
(set-rewrite-stack-limit 4000)

(local (defthm fq468-tied-header-pinned-fields-meet-the-consumer-guard
  (let ((fields (fq468-tied-header-model-fields token))
        (group (logtail 6 token)))
    (implies (and (unsigned-byte-p 12 token) (< token 4019))
             (and (unsigned-byte-p 6 group) (unsigned-byte-p 6 (loghead 6 token))
                  (< (loghead 6 token) (if (equal group 62) 51 64))
                  (unsigned-byte-p 8 (car fields)) (unsigned-byte-p 16 (cdr fields))
                  (<= -12 (logext 8 (car fields))) (<= (logext 8 (car fields)) -10)
                  (< 0 (cdr fields)) (< (cdr fields) 32768))))
  :hints (("Goal"
           :use (qpi-every-legal-token-selects-one-of-the-63-groups
                 fq468-pinned-tied-metadata-record-for-the-selected-token-lane)
           :in-theory (e/d (fq468-tied-header-model-fields fq468-tied-header-token-record
                            fq468-tied-real-metadata-record-p unsigned-byte-p)
                           (loghead logtail logext nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-header-guard-accepts-the-retained-pinned-fields
  (let* ((outs (fq468-outputs envs initst))
         (fields (fq468-tied-header-model-fields token)))
    (implies (and (unsigned-byte-p 12 token) (< token 4019)
                  (fq468-tied-header-consumer-clock token k envs outs)
                  (equal (fq468-tied-header-pair (loghead 6 token) k outs) fields))
             (and (equal (fq468-tied-header-consumer-pin 'header-legal-seen k outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'header-ready-seen k outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'header-exponent-seen k outs) (car fields))
                  (equal (fq468-tied-header-consumer-pin 'header-multiplier-seen k outs) (cdr fields))
                  (unsigned-byte-p 8 (car fields))
                  (unsigned-byte-p 16 (cdr fields)))))
  :hints (("Goal"
           :use (fq468-tied-header-pinned-fields-meet-the-consumer-guard
                 fq468-tied-header-first-sample-has-no-overrides
                 (:instance fq468-g50-embedding-header-accepts-the-legal-fields-of-a-matching-tied-group
                   (base-cycle k)
                   (exp-hi (4vec->upper (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                   (exp-lo (4vec->lower (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                   (mul-hi (4vec->upper (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst))))
                   (mul-lo (4vec->lower (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst))))
                   (exponent (car (fq468-tied-header-model-fields token)))
                   (multiplier (cdr (fq468-tied-header-model-fields token))))
                 (:instance 4vec-elim (x (fq468-tied-header-pin 'exponent-ram-seen k (fq468-outputs envs initst))))
                 (:instance 4vec-elim (x (fq468-tied-header-pin 'multiplier-ram-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-tied-header-consumer-clock fq468-tied-header-select-sample
                            fq468-tied-header-consumer-pin fq468-tied-header-guard-pin fq468-tied-header-pin fq468-outputs
                            fq468-tied-header-guard-fsm-output-map fq468-tied-header-storage-fsm-output-map
                            fq468-embedding-raw-edge-fsm-output-map fq468-clock unsigned-4vec-p
                            fq468-tied-header-pair fq468-tied-header-packed-arrays-defined
                            fq468-tied-header-selected-fields-match)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logtail logext
                            unsigned-byte-p fq468-tied-header-model-fields fq468-tied-header-cell
                            bitops::unsigned-byte-p-of-loghead bitops::unsigned-byte-p-of-logtail
                            acl2::take-of-1 lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-tied-header-consumer-latches-the-pinned-fields-in-its-token-lane
  (let* ((outs (fq468-outputs envs initst))
         (fields (fq468-tied-header-model-fields token)))
    (implies (and (unsigned-byte-p 12 token) (< token 4019)
                  (fq468-tied-header-consumer-clock token k envs outs)
                  (equal (fq468-tied-header-pair (loghead 6 token) k outs) fields))
             (and (equal (fq468-tied-header-consumer-pin 'header-ready-seen k outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'next-phase (+ 2 k) outs) 3)
                  (equal (fq468-tied-header-consumer-pin 'next-column (+ 2 k) outs) 0)
                  (equal (fq468-tied-header-consumer-pin 'next-exponent (+ 2 k) outs) (car fields))
                  (equal (fq468-tied-header-consumer-pin 'next-multiplier (+ 2 k) outs) (cdr fields)))))
  :hints (("Goal"
           :use (fq468-tied-header-guard-accepts-the-retained-pinned-fields
                 fq468-tied-header-acceptance-clock-indices
                 (:instance fq468-g50-embedding-header-acceptance-registers-the-selected-fields
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-tied-header-consumer-clock fq468-tied-header-select-sample
                            fq468-tied-header-consumer-pin fq468-tied-header-guard-pin fq468-tied-header-pin fq468-outputs
                            fq468-tied-header-guard-fsm-output-map fq468-tied-header-storage-fsm-output-map
                            fq468-embedding-raw-edge-fsm-output-map fq468-clock)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take loghead logtail
                            unsigned-byte-p fq468-tied-header-model-fields fq468-tied-header-pair
                            fq468-tied-header-packed-arrays-defined
                            lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-pinned-metadata-capture-and-retention-supply-the-accepted-embedding-header
  (let* ((outs (fq468-outputs envs initst))
         (emit (fq468-after-clocks n (+ 2 k)))
         (lane (loghead 6 token))
         (accept (fq468-after-clocks hold (+ 2 emit)))
         (fields (fq468-tied-header-model-fields token)))
    (implies (and (fq468-tied-metadata-token-emission token n k envs outs)
                  (fq468-tied-header-row-write-clock lane emit envs outs)
                  (fq468-tied-header-row-hold-window hold lane (+ 2 emit) envs outs)
                  (fq468-tied-header-consumer-clock token accept envs outs))
             (and (equal (fq468-tied-header-consumer-pin 'header-ready-seen accept outs) 1)
                  (equal (fq468-tied-header-consumer-pin 'next-phase (+ 2 accept) outs) 3)
                  (equal (fq468-tied-header-consumer-pin 'next-column (+ 2 accept) outs) 0)
                  (equal (fq468-tied-header-consumer-pin 'next-exponent (+ 2 accept) outs) (car fields))
                  (equal (fq468-tied-header-consumer-pin 'next-multiplier (+ 2 accept) outs) (cdr fields)))))
  :hints (("Goal"
           :use (fq468-g50-accepted-pinned-metadata-row-populates-its-token-lane
                 fq468-tied-header-pinned-fields-meet-the-consumer-guard
                 (:instance fq468-g50-tied-header-row-survives-qualified-hold-clocks
                   (lane (loghead 6 token)) (n hold) (k (+ 2 (fq468-after-clocks n (+ 2 k)))))
                 (:instance fq468-g50-tied-header-consumer-latches-the-pinned-fields-in-its-token-lane
                   (k (fq468-after-clocks hold (+ 2 (fq468-after-clocks n (+ 2 k)))))))
           :in-theory (e/d (fq468-tied-metadata-token-emission fq468-tied-metadata-token-emission-schedule
                            unsigned-byte-p)
                           (fq468-outputs fq468-after-clocks fq468-tied-header-row-write-clock
                            fq468-tied-header-row-hold-window fq468-tied-header-consumer-clock
                            fq468-tied-header-consumer-pin fq468-tied-header-model-fields fq468-tied-header-pair
                            fq468-tied-metadata-capture-clock fq468-tied-metadata-emission-window
                            fq468-tied-metadata-reset-released fq468-tied-metadata-live-sample fq468-tied-metadata-pin
                            loghead logtail nth))
           :do-not-induct t))
  :rule-classes nil)
