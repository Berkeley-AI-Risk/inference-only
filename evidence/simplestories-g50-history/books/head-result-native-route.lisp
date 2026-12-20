(in-package "SV")

(include-book "head-result-clock-compose" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-result-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-shell-result-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-datapath-result-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-head-rename-result-probes (names probes)
  (if (endp names)
      nil
    (cons (cons (caar names) (cdr (hons-get (cdar names) probes)))
          (fq468-head-rename-result-probes (cdr names) probes))))

(defund fq468-g50-head-wrapper-view ()
  (fq468-head-rename-result-probes
   '((result-ready . projection-ready) (result-valid . valid-seen)
     (result-row . row-seen) (result-raw . raw-seen)
     (result-exponent . exp-seen) (result-last . last-seen))
   (fq468-head-datapath-result-fsm-output-map)))

(defund fq468-g50-head-datapath-view ()
  (fq468-head-rename-result-probes
   '((phase . phase-seen) (fault . fault-seen) (clear . clear-seen)
     (head-result-index . expected-seen) (head-descriptor . desc-seen)
     (head-ready . ready-seen) (head-valid . head-valid) (head-row . head-row)
     (head-raw . head-raw) (head-exp . head-exponent) (head-last . head-last)
     (head-result-transfer . take-row) (norm-valid . norm-valid))
   (fq468-head-datapath-result-fsm-output-map)))

(defund fq468-g50-head-shell-view ()
  (fq468-head-rename-result-probes
   '((phase . phase-seen) (local-fault . fail-seen) (child-fault . child-seen)
     (upstream . upstream-seen) (fault . shell-fault) (clear . clear-seen)
     (layer-clear . layer-clear) (argmax-ready . ar-seen) (head-ready . sr-seen)
     (head-valid . valid-seen) (head-last . last-seen)
     (head-result-transfer . take-row) (head-last-transfer . take-last))
   (fq468-head-shell-result-fsm-output-map)))

(defund fq468-g50-head-argmax-input-view ()
  (cons (cons 'row-valid (cdr (hons-get 'argmax-valid (fq468-head-shell-result-fsm-output-map))))
        (list
         (list 'row-ready (cdr (assoc-equal 'argmax-ready *fq468-head-result-contacts*)))
         (list 'row-index (cdr (assoc-equal 'argmax-row *fq468-head-result-contacts*)))
         (list 'row-scaled (cdr (assoc-equal 'argmax-raw *fq468-head-result-contacts*)))
         (list 'row-exp (cdr (assoc-equal 'argmax-exponent *fq468-head-result-contacts*)))
         (list 'row-last (cdr (assoc-equal 'argmax-last *fq468-head-result-contacts*))))))

(defund fq468-g50-head-route-known-clock (k outs)
  (let ((wrapper (fq468-g50-head-wrapper-view))
        (datapath (fq468-g50-head-datapath-view))
        (shell (fq468-g50-head-shell-view)))
    (and (unsigned-byte-p 1 (fq468-projection-tile-pin 'fault datapath k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'clear datapath k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'head-descriptor datapath k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'head-ready datapath k outs))
         (unsigned-byte-p 13 (fq468-projection-tile-pin 'head-result-index datapath k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-valid wrapper k outs))
         (unsigned-byte-p 13 (fq468-projection-tile-pin 'result-row wrapper k outs))
         (unsigned-byte-p 50 (fq468-projection-tile-pin 'result-raw wrapper k outs))
         (unsigned-byte-p 8 (fq468-projection-tile-pin 'result-exponent wrapper k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'result-last wrapper k outs))
         (unsigned-byte-p 5 (fq468-projection-tile-pin 'phase shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'local-fault shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'child-fault shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'upstream shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'clear shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'argmax-ready shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'head-ready shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'head-valid shell k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'head-last shell k outs)))))

(defthm fq468-g50-head-result-view-uses-the-same-physical-contacts
  (fq468-head-result-contact-clock (fq468-g50-head-datapath-view)
                                   (fq468-g50-head-shell-view)
                                   (fq468-g50-head-argmax-input-view) k outs)
  :hints (("Goal" :in-theory (enable fq468-head-result-contact-clock fq468-projection-tile-pin
                                    fq468-g50-head-datapath-view fq468-g50-head-shell-view
                                    fq468-g50-head-argmax-input-view)
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-g50-head-route-environment (k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-datapath-result-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (lhprobe-constraintlist-overridemux-eval (fq468-head-shell-result-fsm-constraints)
                                              (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))))

(local
 (defthm fq468-g50-head-result-datapath-view-satisfies-its-clock
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (wrapper (fq468-g50-head-wrapper-view))
          (datapath (fq468-g50-head-datapath-view)))
     (implies (and (fq468-g50-head-route-environment k envs outs)
                   (equal (fq468-projection-tile-pin 'phase datapath k outs) 8)
                   (fq468-g50-head-route-known-clock k outs))
              (fq468-head-datapath-result-clock wrapper datapath k outs)))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-datapath-checks-exact-row-index-and-tail (base-cycle k))
                  (:instance fq468-g50-head-datapath-gates-projection-retirement (base-cycle k))
                  (:instance fq468-g50-head-datapath-preserves-the-encoded-result (base-cycle k)))
            :in-theory (e/d (fq468-g50-head-route-known-clock fq468-g50-head-wrapper-view
                             fq468-g50-head-datapath-view fq468-g50-head-shell-view
                             fq468-g50-head-route-environment fq468-projection-tile-pin
                             fq468-head-datapath-result-clock)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             fq468-head-datapath-result-fsm-constraints fq468-head-shell-result-fsm-constraints))
            :do-not-induct t))
   :rule-classes nil))

(local
 (defthm fq468-g50-head-result-shell-view-satisfies-its-clock
   (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
          (shell (fq468-g50-head-shell-view))
          (argmax (fq468-g50-head-argmax-input-view)))
     (implies (and (fq468-g50-head-route-environment k envs outs)
                   (fq468-g50-head-route-known-clock k outs))
              (fq468-head-shell-result-clock shell argmax k outs)))
   :hints (("Goal"
            :use ((:instance fq468-g50-head-shell-qualifies-ready-with-scan-and-faults (base-cycle k))
                  (:instance fq468-g50-head-shell-transfer-and-tail-match-its-handshake (base-cycle k)))
            :in-theory (e/d (fq468-g50-head-route-known-clock fq468-g50-head-wrapper-view
                             fq468-g50-head-datapath-view fq468-g50-head-shell-view
                             fq468-g50-head-argmax-input-view fq468-g50-head-route-environment
                             fq468-projection-tile-pin fq468-head-shell-result-clock)
                            (fsm-eval g50-candidate-board-fsm lhs-eval-zx unsigned-byte-p
                             lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                             fq468-head-datapath-result-fsm-constraints fq468-head-shell-result-fsm-constraints))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-g50-head-projection-routes-to-the-physical-argmax-on-the-same-clock
  (let* ((outs (fsm-eval envs initst (g50-candidate-board-fsm)))
         (wrapper (fq468-g50-head-wrapper-view))
         (datapath (fq468-g50-head-datapath-view))
         (shell (fq468-g50-head-shell-view))
         (argmax (fq468-g50-head-argmax-input-view)))
    (implies (and (fq468-g50-head-route-environment k envs outs)
                  (equal (fq468-projection-tile-pin 'phase datapath k outs) 8)
                  (fq468-g50-head-route-known-clock k outs))
             (and (fq468-head-result-route-clock wrapper datapath shell argmax k outs)
                  (equal (fq468-projection-tile-pin 'head-result-transfer datapath k outs)
                         (fq468-projection-tile-pin 'head-result-transfer shell k outs))
                  (equal (fq468-projection-tile-pin 'norm-valid datapath k outs) 0))))
  :hints (("Goal"
           :use (fq468-g50-head-result-datapath-view-satisfies-its-clock
                 fq468-g50-head-result-shell-view-satisfies-its-clock
                 (:instance fq468-g50-head-result-view-uses-the-same-physical-contacts
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm))))
                 (:instance fq468-head-result-route-follows-from-datapath-shell-and-contact-clocks
                            (outs (fsm-eval envs initst (g50-candidate-board-fsm)))
                            (wrapper (fq468-g50-head-wrapper-view))
                            (datapath (fq468-g50-head-datapath-view))
                            (shell (fq468-g50-head-shell-view))
                            (argmax (fq468-g50-head-argmax-input-view))))
           :in-theory (disable fsm-eval g50-candidate-board-fsm)
           :do-not-induct t))
  :rule-classes nil)
