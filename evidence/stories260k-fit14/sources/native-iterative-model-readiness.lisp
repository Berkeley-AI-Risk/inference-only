(in-package "SV")
(include-book "native-slow-model-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-iterative-real-port-register-values
  (implies (booleanp rootp)
    (and (equal (svex-eval (m5d-vg-status-bit (if rootp "busy_q_0" "busy_q")) env)
                (nth 0 (s14-fitted-slow-control-view rootp env)))
         (equal (svex-eval (m5d-vg-status-bit (if rootp "root_valid" "div_valid")) env)
                (nth 1 (s14-fitted-slow-control-view rootp env)))))
  :hints (("Goal" :cases ((equal rootp nil))
    :in-theory (union-theories '(booleanp s14-fitted-slow-control-view
                    (:e m5d-vg-status-bit) (:e s14-slow-projected-control-rows) (:e s14-public-previous-term)
                    nth (:e zp) (:e equal) (:e consp) (:e car) (:e cdr) car-cons cdr-cons)
                  (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-iterative-code-selects-the-literal-operation
  (and (equal (equal (s14-op-code op *s14-operation-order*) 11) (equal op :isqrt))
       (equal (equal (s14-op-code op *s14-operation-order*) 9) (equal op :div)))
  :hints (("Goal" :in-theory (enable s14-op-code)))))

(local
 (defthmd s14-first-iterative-cursor-word-is-nth-zero
  (equal (nth 0 cursor) (car cursor))
  :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthmd s14-model-age-reports-ready-and-valid
  (let* ((op (acl2::m5d-clock-source-op (nth 2 cursor) (nth 7 cursor) (nth 8 cursor)))
         (engine (if rootp :isqrt :div))
         (age (nth 3 cursor)))
  (implies (and (booleanp rootp) (equal (car cursor) 1)
                (equal (s14-op-code op *s14-operation-order*) (if rootp 11 9))
                (acl2::m5d-slow-model-cursor-status engine cursor controls))
   (and (implies (equal age 2)
                 (and (equal (nth 0 controls) 0) (equal (nth 1 controls) 0)))
        (implies (equal age 127) (equal (nth 1 controls) 1)))))
  :hints (("Goal"
    :use ((:instance s14-iterative-code-selects-the-literal-operation
               (op (acl2::m5d-clock-source-op (nth 2 cursor) (nth 7 cursor) (nth 8 cursor)))))
    :in-theory (union-theories '(acl2::m5d-slow-model-cursor-status acl2::m5d-slow-engine-selected
                 acl2::m5d-slow-age-status s14-iterative-code-selects-the-literal-operation
                 s14-first-iterative-cursor-word-is-nth-zero
                 (:e equal) (:e <) (:e binary-+) (:e unary--) (:e integerp))
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-original-iterative-status-supplies-both-real-ready-and-valid-contacts
 (let* ((view (m5d-vg-cursor-view prior))
        (env (s14-public-native-base rst rx prior))
        (engine (if rootp :isqrt :div))
        (code (if rootp 11 9))
        (busy (svex-eval (m5d-vg-status-bit (if rootp "busy_q_0" "busy_q")) env))
        (valid (svex-eval (m5d-vg-status-bit (if rootp "root_valid" "div_valid")) env))
        (op (svex-eval (car (m5d-vg-decoder)) env))
        (age (svex-eval (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env)))
  (implies (and (booleanp rootp) (equal (car view) 1)
                (acl2::m5d-hardware-coordinate-p (nth 2 view) (nth 7 view) (nth 8 view) (nth 9 view))
                (acl2::m5d-slow-model-cursor-status engine view (s14-fitted-slow-control-view rootp prior)))
    (and (implies (and (equal op code) (equal age 2))
                   (and (equal busy 0) (equal valid 0)))
         (implies (and (equal op code) (equal age 127))
                   (equal valid 1)))))
 :hints (("Goal"
     :use ((:instance s14-iterative-real-port-register-values (env (s14-public-native-base rst rx prior)))
           s14-iterative-argument-view-is-the-actual-prior-busy-valid-and-count
           s14-current-busy-fault-and-age-terms-read-the-delay-registers
           s14-actual-active-op-decode-selects-the-original-m1-source-operation
           (:instance s14-model-age-reports-ready-and-valid (cursor (m5d-vg-cursor-view prior))
                                           (controls (s14-fitted-slow-control-view rootp prior))))
     :in-theory (union-theories '((:e m5d-vg-status-bit) (:e bitp) (:e equal))
                              (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))
