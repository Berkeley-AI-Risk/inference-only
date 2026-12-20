(in-package "SV")

(include-book "projection-result-wrapper-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-adapter-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-emit-output" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-result-wrapper" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-projection-native-wrapper-view ()
  (fq468-projection-rename-probes
   '((phase . phase-seen) (expected-row . expected-seen) (rows . rows-seen)
     (group-last-row . gl-seen) (integrated-fail . if-seen) (clear . clear-seen)
     (result-error . re-seen) (result-ready . ready-seen) (result-valid . valid-seen)
     (result-row . offered-row) (result-raw . offered-raw) (result-exponent . offered-exp)
     (result-last . offered-job-last))
   (fq468-projection-result-wrapper-ports-fsm-output-map)))

(local (defthm fq468-projection-wrapper-and-native-engine-use-the-adapter-ports
  (let ((engine (fq468-g50-projection-native-postscale-view))
        (ports (fq468-projection-result-wrapper-ports-fsm-output-map))
        (adapter (fq468-projection-result-adapter-ports-fsm-output-map)))
    (and (equal (fq468-projection-result-adapter-ports-fsm-constraints)
                (fq468-projection-result-wrapper-ports-fsm-constraints))
         (equal (cadr (hons-get 'result-valid engine)) (cadr (hons-get 'engine-valid-seen adapter)))
         (equal (cadr (hons-get 'result-row engine)) (cadr (hons-get 'engine-row-seen adapter)))
         (equal (cadr (hons-get 'result-raw engine)) (cadr (hons-get 'engine-raw-seen adapter)))
         (equal (cadr (hons-get 'result-exponent engine)) (cadr (hons-get 'engine-exp-seen adapter)))
         (equal (cadr (hons-get 'result-last engine)) (cadr (hons-get 'engine-last-seen adapter)))
         (equal (cadr (hons-get 'ev-seen ports)) (cadr (hons-get 'parent-valid adapter)))
         (equal (cadr (hons-get 'er-seen ports)) (cadr (hons-get 'parent-row adapter)))
         (equal (cadr (hons-get 'ew-seen ports)) (cadr (hons-get 'parent-raw adapter)))
         (equal (cadr (hons-get 'ee-seen ports)) (cadr (hons-get 'parent-exp adapter)))
         (equal (cadr (hons-get 'el-seen ports)) (cadr (hons-get 'parent-last adapter)))
         (equal (cadr (hons-get 'result-ready engine)) (cadr (hons-get 'engine-ready ports)))))
  :hints (("Goal" :in-theory (enable fq468-g50-projection-native-postscale-view
                                   fq468-projection-postscale-ports-fsm-output-map
                                   fq468-projection-result-wrapper-ports-fsm-output-map
                                   fq468-projection-result-adapter-ports-fsm-output-map
                                   fq468-projection-result-adapter-ports-fsm-constraints
                                   fq468-projection-result-wrapper-ports-fsm-constraints)))
  :rule-classes nil))

(defund fq468-projection-native-wrapper-inputs (k envs outs)
  (let* ((engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (valid (fq468-projection-tile-pin 'result-valid engine k outs))
         (rows (fq468-projection-tile-pin 'rows wrapper k outs)))
    (and (fq468-clock (fq468-projection-result-wrapper-ports-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 valid)
         (unsigned-byte-p 3 (fq468-projection-tile-pin 'phase wrapper k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'integrated-fail wrapper k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'clear wrapper k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-ready wrapper k outs))
         (implies (equal valid 1)
                  (and (unsigned-byte-p 13 rows) (< 0 rows)
                       (unsigned-byte-p 13 (fq468-projection-tile-pin 'expected-row wrapper k outs))
                       (unsigned-byte-p 13 (fq468-projection-tile-pin 'group-last-row wrapper k outs))
                       (unsigned-byte-p 13 (fq468-projection-tile-pin 'result-row engine k outs))
                       (unsigned-byte-p 50 (fq468-projection-tile-pin 'result-raw engine k outs))
                       (unsigned-byte-p 8 (fq468-projection-tile-pin 'result-exponent engine k outs))
                       (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-last engine k outs)))))))

(defund fq468-projection-native-wrapper-matching-tag-p (engine wrapper k outs)
  (let ((row (fq468-projection-tile-pin 'result-row engine k outs)))
    (and (equal (fq468-projection-tile-pin 'phase wrapper k outs) 3)
         (equal row (fq468-projection-tile-pin 'expected-row wrapper k outs))
         (< row (fq468-projection-tile-pin 'rows wrapper k outs))
         (equal (fq468-projection-tile-pin 'result-last engine k outs)
                (if (equal row (fq468-projection-tile-pin 'group-last-row wrapper k outs)) 1 0)))))

(defthm fq468-g50-native-wrapper-on-a-live-offer-uses-the-exact-row-guard
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view))
         (matching (fq468-projection-native-wrapper-matching-tag-p engine wrapper k outs))
         (gate (and matching (equal (fq468-projection-tile-pin 'integrated-fail wrapper k outs) 0)
                    (equal (fq468-projection-tile-pin 'clear wrapper k outs) 0))))
    (implies (and (fq468-projection-native-wrapper-inputs k envs outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine k outs) 1))
             (and (equal (fq468-projection-tile-pin 'result-error wrapper k outs) (if matching 0 1))
                  (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) (if gate 1 0))
                  (equal (fq468-projection-tile-pin 'result-ready engine k outs)
                         (if (and gate (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 1)) 1 0))
                  (implies gate
                           (and (equal (fq468-projection-tile-pin 'result-row wrapper k outs)
                                       (fq468-projection-tile-pin 'result-row engine k outs))
                                (equal (fq468-projection-tile-pin 'result-raw wrapper k outs)
                                       (fq468-projection-tile-pin 'result-raw engine k outs))
                                (equal (fq468-projection-tile-pin 'result-exponent wrapper k outs)
                                       (fq468-projection-tile-pin 'result-exponent engine k outs))
                                (equal (fq468-projection-result-wrapper-record engine wrapper k outs)
                                       (fq468-projection-scale-output-record engine k outs))
                                (equal (fq468-projection-tile-pin 'result-last wrapper k outs)
                                       (if (equal (+ 1 (fq468-projection-tile-pin 'result-row engine k outs))
                                                  (fq468-projection-tile-pin 'rows wrapper k outs))
                                           1 0)))))))
  :hints (("Goal"
           :use (fq468-projection-wrapper-and-native-engine-use-the-adapter-ports
                 (:instance fq468-g50-projection-adapter-forwards-engine-result-valid (base-cycle k))
                 (:instance fq468-g50-projection-adapter-forwards-engine-result-payload (base-cycle k))
                 (:instance fq468-g50-projection-wrapper-shares-one-result-gate (base-cycle k))
                 (:instance fq468-g50-projection-wrapper-rejects-a-mismatched-valid-tag (base-cycle k))
                 (:instance fq468-g50-projection-wrapper-publishes-the-valid-engine-payload (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-wrapper-inputs fq468-projection-native-wrapper-matching-tag-p
                            fq468-projection-result-wrapper-record fq468-projection-scale-output-record
                            fq468-g50-projection-native-wrapper-view fq468-g50-projection-native-postscale-view
                            fq468-projection-result-wrapper-ports-fsm-output-map
                            fq468-projection-result-adapter-ports-fsm-output-map fq468-projection-tile-pin
                            fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p logext
                            lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval acl2::take-of-1
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-wrapper-on-an-empty-offer-holds-valid-low-without-reading-stale-tags
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view)))
    (implies (and (fq468-projection-native-wrapper-inputs k envs outs)
                  (equal (fq468-projection-tile-pin 'result-valid engine k outs) 0))
             (and (equal (fq468-projection-tile-pin 'result-error wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'result-valid wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'result-raw wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'result-exponent wrapper k outs) 0)
                  (equal (fq468-projection-tile-pin 'result-ready engine k outs)
                         (if (and (equal (fq468-projection-tile-pin 'phase wrapper k outs) 3)
                                  (equal (fq468-projection-tile-pin 'integrated-fail wrapper k outs) 0)
                                  (equal (fq468-projection-tile-pin 'clear wrapper k outs) 0)
                                  (equal (fq468-projection-tile-pin 'result-ready wrapper k outs) 1))
                             1 0)))))
  :hints (("Goal"
           :use (fq468-projection-wrapper-and-native-engine-use-the-adapter-ports
                 (:instance fq468-g50-projection-adapter-forwards-engine-result-valid (base-cycle k))
                 (:instance fq468-g50-projection-wrapper-masks-an-empty-engine-offer (base-cycle k)))
           :in-theory (e/d (fq468-projection-native-wrapper-inputs fq468-g50-projection-native-wrapper-view
                            fq468-g50-projection-native-postscale-view fq468-projection-result-wrapper-ports-fsm-output-map
                            fq468-projection-result-adapter-ports-fsm-output-map
                            fq468-projection-tile-pin fq468-clock fq468-outputs)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take unsigned-byte-p
                            lhs-eval-zx-of-cons nthcdr-of-fsm-eval-is-fsm-eval acl2::take-of-1
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-native-wrapper-and-engine-agree-on-every-result-transfer
  (let* ((outs (fq468-outputs envs initst))
         (engine (fq468-g50-projection-native-postscale-view))
         (wrapper (fq468-g50-projection-native-wrapper-view)))
    (implies (fq468-projection-native-wrapper-inputs k envs outs)
             (and (equal (fq468-projection-wrapper-takes-result wrapper k outs)
                         (fq468-projection-scale-takes-result engine k outs))
                  (implies (fq468-projection-wrapper-takes-result wrapper k outs)
                           (equal (fq468-projection-result-wrapper-record engine wrapper k outs)
                                  (fq468-projection-scale-output-record engine k outs))))))
  :hints (("Goal"
           :use (fq468-g50-native-wrapper-on-a-live-offer-uses-the-exact-row-guard
                 fq468-g50-native-wrapper-on-an-empty-offer-holds-valid-low-without-reading-stale-tags)
           :in-theory (e/d (fq468-projection-native-wrapper-inputs fq468-projection-wrapper-takes-result
                            fq468-projection-scale-takes-result unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-projection-tile-pin fq468-clock
                            fq468-projection-native-wrapper-matching-tag-p fq468-projection-result-wrapper-record
                            fq468-projection-scale-output-record))
           :do-not-induct t))
  :rule-classes nil)
