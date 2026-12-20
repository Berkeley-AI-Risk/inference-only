(in-package "SV")

(include-book "final-rms-normalizer-output-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-output-to-head" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "terminal-final-rms-ready-route" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthm fq468-final-rms-normalizer-accessors-observe-the-routed-buses
   (and (equal (qfn-o-resv-at k outs) (fq468-final-rms-control-route-pin 'model-valid k outs))
        (equal (qfn-h-resrdy-at k outs) (fq468-final-rms-control-route-pin 'model-ready k outs))
        (equal (qfn-ridx-at k outs) (fq468-final-rms-result-route-pin 'normalizer-row k outs))
        (equal (qfn-rman-at k outs) (fq468-final-rms-result-route-pin 'normalizer-word k outs))
        (equal (qfn-rexp-at k outs) (fq468-final-rms-result-route-pin 'normalizer-exponent k outs))
        (equal (qfn-rlast-at k outs) (fq468-final-rms-result-route-pin 'normalizer-tail k outs)))
   :hints (("Goal"
            :in-theory (e/d (qfn-o-resv-at qfn$o-resv qfn-h-resrdy-at qfn$h-resrdy
                             qfn-ridx-at qfn$r-ridx qfn-rman-at qfn$r-rman
                             qfn-rexp-at qfn$r-rexp qfn-rlast-at qfn$r-rlast
                             fq468-final-rms-control-route-pin fq468-final-rms-result-route-pin)
                            (lhs-eval-zx nth))))
   :rule-classes nil))

(local
 (defthm fq468-final-rms-output-clock-observes-one-accepted-normalizer-result
   (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
     (implies (fq468-final-rms-output-clock k envs outs)
              (and (equal (fq468-final-rms-output-offers-result k outs)
                          (fq468-final-rms-normalizer-takes-result k outs))
                   (equal (fq468-final-rms-output-record k outs)
                          (fq468-final-rms-normalizer-result-record k outs)))))
   :hints (("Goal"
            :use (fq468-g50-final-rms-qualified-result-clock-opens-the-normalizer-ready-pin
                  (:instance fq468-final-rms-normalizer-accessors-observe-the-routed-buses
                             (outs (fsm-eval envs initst (g50-candidate-board-fsm)))))
            :in-theory (e/d (fq468-final-rms-output-offers-result fq468-final-rms-output-record
                             fq468-final-rms-normalizer-takes-result
                             fq468-final-rms-normalizer-result-record)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr fix take
                             qfn-o-resv-at qfn-h-resrdy-at qfn-ridx-at qfn-rman-at qfn-rexp-at qfn-rlast-at
                             fq468-final-rms-output-clock fq468-final-rms-control-route-pin
                             fq468-final-rms-result-route-pin
                             svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval logext))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-final-rms-shell-sees-the-accepted-normalizer-records
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp n) (natp k)
                  (fq468-final-rms-output-window n k envs outs))
             (equal (fq468-final-rms-output-records n k outs)
                    (fq468-final-rms-normalizer-results n k outs))))
  :hints (("Goal"
           :induct (fq468-final-rms-output-window n k envs (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-final-rms-output-clock
                               fq468-final-rms-output-offers-result fq468-final-rms-output-record
                               fq468-final-rms-normalizer-takes-result fq468-final-rms-normalizer-result-record)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use fq468-final-rms-output-clock-observes-one-accepted-normalizer-result
           :do-not-induct t))
  :rule-classes nil)

(local
 (defthm fq468-final-rms-reference-result-lists-agree
   (equal (fq468-final-rms-normalizer-reference-results n row 256 normalized)
          (fq468-final-rms-output-reference n row (cdr normalized) (car normalized)))
   :hints (("Goal"
            :induct (fq468-final-rms-output-reference n row (cdr normalized) (car normalized))
            :in-theory (e/d (fq468-final-rms-normalizer-reference-result) (nth))))))

(defthm fq468-g50-final-rms-completed-normalizer-supplies-the-shell-output-records
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (end (+ k (* 2 n)))
         (normalized (acl2::ssv-normalize-mixed values exps)))
    (implies (and (natp k) (natp n) (equal (len values) 256)
                  (qfh-physical-window n k envs outs)
                  (fq468-final-rms-normalizer-drain-window n k outs)
                  (qfh-invariant k (list values exps 0) outs)
                  (equal (qfn-state-at end outs) 10)
                  (fq468-final-rms-output-window n k envs outs))
             (equal (fq468-final-rms-output-records n k outs)
                    (fq468-final-rms-output-reference 256 0 (cdr normalized) (car normalized)))))
  :hints (("Goal"
           :use (fq468-g50-final-rms-normalizer-done-supplies-the-complete-normalized-frame
                 fq468-g50-final-rms-shell-sees-the-accepted-normalizer-records)
           :in-theory (disable fsm-eval g50-candidate-board-fsm fq468-final-rms-output-window
                               qfn-state-at qfh-invariant qfh-physical-window
                               fq468-final-rms-normalizer-drain-window fq468-final-rms-output-records
                               fq468-final-rms-normalizer-results fq468-final-rms-output-reference
                               fq468-final-rms-normalizer-reference-results acl2::ssv-normalize-mixed)
           :do-not-induct t))
  :rule-classes nil)
