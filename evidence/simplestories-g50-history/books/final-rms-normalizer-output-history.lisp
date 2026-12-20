(in-package "SV")

(include-book "final-rms-normalizer-input-calendar" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-final-rms-normalizer-takes-result (k outs)
  (and (equal (qfn-o-resv-at k outs) 1) (equal (qfn-h-resrdy-at k outs) 1)))

(defund fq468-final-rms-normalizer-result-record (k outs)
  (list (qfn-ridx-at k outs) (logext 16 (qfn-rman-at k outs))
        (logext 8 (qfn-rexp-at k outs)) (qfn-rlast-at k outs)))

(defun fq468-final-rms-normalizer-results (n k outs)
  (if (zp n)
      nil
    (let ((rest (fq468-final-rms-normalizer-results (1- n) (+ 2 k) outs)))
      (if (fq468-final-rms-normalizer-takes-result k outs)
          (cons (fq468-final-rms-normalizer-result-record k outs) rest)
        rest))))

(defund fq468-final-rms-normalizer-reference-result (rank rows normalized)
  (list rank (nth rank (cdr normalized)) (car normalized)
        (if (equal rank (1- rows)) 1 0)))

(defun fq468-final-rms-normalizer-reference-results (n rank rows normalized)
  (if (zp n)
      nil
    (cons (fq468-final-rms-normalizer-reference-result rank rows normalized)
          (fq468-final-rms-normalizer-reference-results (1- n) (+ 1 rank) rows normalized))))

(defund fq468-final-rms-normalizer-drain-clock (k outs)
  (and (equal (qfn-i-reset-n-at k outs) 1)
       (equal (qfn-h-clear-at k outs) 0)
       (not (and (equal (qfn-h-startv-at k outs) 1)
                 (equal (qfn-o-startrdy-at k outs) 1)))
       (not (fq468-final-rms-normalizer-takes-input k outs))))

(defun fq468-final-rms-normalizer-drain-window (n k outs)
  (if (zp n)
      t
    (and (fq468-final-rms-normalizer-drain-clock k outs)
         (fq468-final-rms-normalizer-drain-window (1- n) (+ 2 k) outs))))

(local (defun fq468-final-rms-normalizer-drain-induct (n k rank outs)
  (if (zp n)
      (list k rank)
    (fq468-final-rms-normalizer-drain-induct
     (1- n) (+ 2 k) (if (fq468-final-rms-normalizer-takes-result k outs) (+ 1 rank) rank) outs))))

(defthm fq468-final-rms-normalizer-drain-advances-only-the-result-count
  (implies (and (natp rank) (fq468-final-rms-normalizer-drain-window n k outs))
           (equal (fq468-final-rms-raw-frame n k (list values exps rank) outs)
                  (list values exps (+ rank (len (fq468-final-rms-normalizer-results n k outs))))))
  :hints (("Goal"
           :induct (fq468-final-rms-normalizer-drain-induct n k rank outs)
           :in-theory (e/d (fq468-final-rms-normalizer-drain-window fq468-final-rms-normalizer-drain-clock
                            fq468-final-rms-normalizer-takes-input fq468-final-rms-normalizer-takes-result
                            fq468-final-rms-raw-frame fq468-final-rms-raw-frame-edge fq468-final-rms-normalizer-results)
                           (qfn-h-startv-at qfn-o-startrdy-at qfn-h-inv-at qfn-o-inrdy-at
                            qfn-h-inraw-at qfn-h-inexp-at qfn-o-resv-at qfn-h-resrdy-at
                            qfn-i-reset-n-at qfn-h-clear-at fq468-final-rms-normalizer-result-record))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-final-rms-normalizer-drain-keeps-the-invariant-at-the-next-clock
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k) (natp rank)
                  (qfh-invariant k (list values exps rank) outs)
                  (qfn-physical-clock k envs outs) (qfn-signals-ok-at k envs outs)
                  (fq468-final-rms-normalizer-drain-clock k outs))
             (qfh-invariant (+ 2 k)
               (list values exps (if (fq468-final-rms-normalizer-takes-result k outs) (+ 1 rank) rank)) outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-normalizer-invariant-follows-the-physical-clock-history
                   (n 1) (history (list values exps rank)))
                 (:instance fq468-g50-final-rms-physical-handshakes-collect-the-accepted-normalizer-frame
                   (clocks 1) (history (list values exps rank))))
           :expand ((:free (k envs outs) (qfh-physical-window 1 k envs outs))
                    (:free (k history outs) (fq468-final-rms-raw-frame 1 k history outs)))
           :in-theory (e/d (fq468-final-rms-normalizer-takes-result fq468-final-rms-normalizer-drain-clock
                            fq468-final-rms-normalizer-takes-input fq468-final-rms-raw-frame-edge)
                           (fsm-eval g50-candidate-board-fsm qfh-invariant qfh-history
                            qfn-physical-clock qfn-signals-ok-at qfn-h-startv-at qfn-o-startrdy-at
                            qfn-h-inv-at qfn-o-inrdy-at qfn-h-inraw-at qfn-h-inexp-at qfn-o-resv-at qfn-h-resrdy-at))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-final-rms-normalizer-result-offer-is-exact-at-its-rank
  (let ((outs (fsm-eval envs initst (g50-candidate-board-fsm))))
    (implies (and (natp k) (qfh-invariant k (list values exps rank) outs)
                  (qfn-physical-clock k envs outs) (qfn-signals-ok-at k envs outs)
                  (fq468-final-rms-normalizer-takes-result k outs))
             (equal (fq468-final-rms-normalizer-result-record k outs)
                    (fq468-final-rms-normalizer-reference-result
                     rank (len values) (acl2::ssv-normalize-mixed values exps)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-normalizer-offers-the-common-exponent-and-indexed-mantissa
                   (history (list values exps rank))))
           :in-theory (e/d (fq468-final-rms-normalizer-takes-result fq468-final-rms-normalizer-result-record
                            fq468-final-rms-normalizer-reference-result)
                           (fsm-eval g50-candidate-board-fsm qfh-invariant acl2::ssv-normalize-mixed
                            qfn-physical-clock qfn-signals-ok-at qfn-o-resv-at qfn-h-resrdy-at
                            qfn-ridx-at qfn-rman-at qfn-rexp-at qfn-rlast-at logext nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-final-rms-normalizer-results-follow-the-frozen-input-history
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (results (fq468-final-rms-normalizer-results n k outs)))
    (implies (and (natp k) (natp rank)
                  (qfh-physical-window n k envs outs)
                  (fq468-final-rms-normalizer-drain-window n k outs)
                  (qfh-invariant k (list values exps rank) outs))
             (equal results
                    (fq468-final-rms-normalizer-reference-results
                     (len results) rank (len values) (acl2::ssv-normalize-mixed values exps)))))
  :hints (("Goal"
           :induct (fq468-final-rms-normalizer-drain-induct n k rank (fsm-eval envs initst (g50-candidate-board-fsm)))
           :in-theory (e/d (qfh-physical-window fq468-final-rms-normalizer-drain-window
                            fq468-final-rms-normalizer-results fq468-final-rms-normalizer-reference-results)
                           (qfh-invariant qfn-physical-clock qfn-signals-ok-at fsm-eval g50-candidate-board-fsm
                            fq468-final-rms-normalizer-takes-result fq468-final-rms-normalizer-drain-clock
                            fq468-final-rms-normalizer-result-record fq468-final-rms-normalizer-reference-result
                            acl2::ssv-normalize-mixed))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use (fq468-final-rms-normalizer-result-offer-is-exact-at-its-rank
                               fq468-final-rms-normalizer-drain-keeps-the-invariant-at-the-next-clock)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-final-rms-normalizer-done-count-matches-its-accepted-inputs
  (implies (and (qfh-invariant k (list values exps rank) outs)
                (equal (qfn-state-at k outs) 10))
           (equal rank (len values)))
  :hints (("Goal"
           :use ((:instance acl2::nrm-inv-when-done
                   (acl2::state (qfn-state-at k outs))
                   (acl2::fitlen (qfn-fitlen-at k outs))
                   (acl2::fitsrc (logext 8 (qfn-fitsrc-at k outs)))
                   (acl2::fitzero (qfn-fitzero-at k outs))
                   (acl2::fitfirst (logext 8 (qfn-fitfirst-at k outs)))
                   (acl2::layer (qfn-layer-at k outs)) (acl2::job (qfn-job-at k outs))
                   (acl2::rows (qfn-rows-at k outs)) (acl2::cap (qfn-cap-at k outs))
                   (acl2::scan (qfn-scan-at k outs)) (acl2::cand (logext 8 (qfn-cand-at k outs)))
                   (acl2::anynz (qfn-anynz-at k outs)) (acl2::allfit (qfn-allfit-at k outs))
                   (acl2::client (qfn-client-at k outs)) (acl2::cycles (qfn-cycles-at k outs))
                   (acl2::mem (qfn-mem-at k outs)) (acl2::rd (qfn-rd-at k outs))
                   (acl2::ridx (qfn-ridx-at k outs)) (acl2::rman (logext 16 (qfn-rman-at k outs)))
                   (acl2::rexp (logext 8 (qfn-rexp-at k outs))) (acl2::rlast (qfn-rlast-at k outs))
                   (acl2::fault (qfn-fault-at k outs)) (acl2::sstate (qfn-sstate-at k outs))
                   (acl2::svalid (qfn-svalid-at k outs)) (acl2::sresult (logext 64 (qfn-sresult-at k outs)))
                   (acl2::sfault (qfn-sfault-at k outs)) (acl2::ssource (qfn-ssource-at k outs))
                   (acl2::slow (qfn-slow-at k outs)) (acl2::sshifted (qfn-sshifted-at k outs))
                   (acl2::samount (qfn-samount-at k outs)) (acl2::sleft (qfn-sleft-at k outs))
                   (acl2::sneg (qfn-sneg-at k outs)) (acl2::szero (qfn-szero-at k outs))
                   (acl2::sbad (qfn-sbad-at k outs))
                   (acl2::count rank) (acl2::values values) (acl2::exps exps)))
           :in-theory (union-theories '(qfn-model-state-at qfh-invariant car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-final-rms-normalizer-done-supplies-the-complete-normalized-frame
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (end (+ k (* 2 n)))
         (results (fq468-final-rms-normalizer-results n k outs)))
    (implies (and (natp n) (natp k)
                  (qfh-physical-window n k envs outs)
                  (fq468-final-rms-normalizer-drain-window n k outs)
                  (qfh-invariant k (list values exps 0) outs)
                  (equal (qfn-state-at end outs) 10))
             (and (equal (len results) (len values))
                  (equal results (fq468-final-rms-normalizer-reference-results
                                  (len values) 0 (len values) (acl2::ssv-normalize-mixed values exps))))))
  :hints (("Goal"
           :use ((:instance fq468-g50-final-rms-normalizer-results-follow-the-frozen-input-history (rank 0))
                 (:instance fq468-g50-final-rms-normalizer-invariant-follows-the-physical-clock-history
                   (history (list values exps 0)))
                 (:instance fq468-g50-final-rms-physical-handshakes-collect-the-accepted-normalizer-frame
                   (clocks n) (history (list values exps 0)))
                 (:instance fq468-final-rms-normalizer-drain-advances-only-the-result-count
                   (rank 0) (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-final-rms-normalizer-done-count-matches-its-accepted-inputs
                   (k (+ k (* 2 n))) (outs (fsm-eval envs initst (g50-candidate-board-fsm)))
                   (rank (len (fq468-final-rms-normalizer-results n k (fsm-eval envs initst (g50-candidate-board-fsm)))))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm qfh-physical-window qfh-invariant qfh-history
                               qfn-state-at fq468-final-rms-normalizer-drain-window fq468-final-rms-raw-frame
                               fq468-final-rms-normalizer-results fq468-final-rms-normalizer-reference-results
                               acl2::ssv-normalize-mixed)
           :do-not-induct t))
  :rule-classes nil)
