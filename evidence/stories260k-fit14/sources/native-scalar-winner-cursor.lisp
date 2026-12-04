; Identify the actual enabled winner clocks by the fitted old cursor.
(in-package "SV")

(include-book "native-scalar-winner-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-phase-eval" :dir :fit14-v2 :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-winner-frame-contact-pair (key)
  (let ((sample (s14-snapshot-field-equations))
        (old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
    (case key
      (:pc (cons (nth 11 sample) (nth 2 old)))
      (:age (cons (nth 12 sample) (nth 3 old)))
      (:busy (cons (nth 9 sample) (nth 0 old)))
      (:fault (cons (nth 10 sample) (nth 1 old)))
      (otherwise (cons (nth 7 sample)
                       (s14-public-limit-term 1 (svex-var "service_rst_n")))))))

(local
 (defthmd s14-winner-frame-no-masks
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
     :in-theory (enable svex-env-check-boolmasks)))))

(defun s14-winner-frame-check-field (key name)
  (declare (xargs :mode :program))
  (let* ((pair (s14-winner-frame-contact-pair key))
         (proof (s14-public-proof-for-difference (s14-public-bit-difference (car pair) (cdr pair)) nil)))
    `(defthmd ,name
       (equal (svex-eval (car (s14-winner-frame-contact-pair ,key)) env)
              (svex-eval (cdr (s14-winner-frame-contact-pair ,key)) env))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                    (lhs (car (s14-winner-frame-contact-pair ,key)))
                    (rhs (cdr (s14-winner-frame-contact-pair ,key)))
                    (masks nil) (proof ',proof))
                s14-winner-frame-no-masks)
         :in-theory (union-theories '((:e s14-winner-frame-contact-pair)
                      (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                      (:e svar-boolmasks-p) car-cons cdr-cons)
                    (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(local (make-event (value (s14-winner-frame-check-field :pc 's14-winner-pc-contact-is-the-cursor-pc))))
(local (make-event (value (s14-winner-frame-check-field :age 's14-winner-age-contact-is-the-cursor-age))))
(local (make-event (value (s14-winner-frame-check-field :busy 's14-winner-busy-contact-is-the-cursor-busy))))
(local (make-event (value (s14-winner-frame-check-field :fault 's14-winner-fault-contact-is-the-cursor-fault))))
(local (make-event (value (s14-winner-frame-check-field :rst 's14-winner-reset-contact-is-the-sampled-reset))))

(local
 (defthmd s14-winner-frame-nth-of-evaluated-terms
   (implies (and (natp n) (< n (len terms)))
     (equal (nth n (svexlist-eval terms env)) (svex-eval (nth n terms) env)))
   :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))

(defthmd s14-fitted-winner-command-inputs-come-from-the-actual-old-cursor-and-pins
  (let* ((view (m5d-vg-cursor-view prior))
         (pre (s14-public-native-pre prior rst rx)))
    (implies (bitp rst)
      (equal (s14-winner-native-command-fields prior rst rx)
             (list (nth 2 view) (nth 3 view) (nth 0 view) (nth 1 view) rst
                   (svex-env-lookup "chip/service/n216_7" pre)))))
  :hints (("Goal"
    :use (m5d-vg-view-reads-the-actual-prior-registers
          s14-event-routed-one-pre s14-uart-base-and-command-cut-share-the-sampled-reset
          (:instance s14-event-routed-reset-limit-is-the-public-bit (env (s14-public-native-base rst rx prior)))
          (:instance s14-event-routed-old-field-of-environment (i 0) (env (s14-public-native-base rst rx prior)))
          (:instance s14-event-routed-old-field-of-environment (i 1) (env (s14-public-native-base rst rx prior)))
          (:instance s14-event-routed-old-field-of-environment (i 2) (env (s14-public-native-base rst rx prior)))
          (:instance s14-event-routed-old-field-of-environment (i 3) (env (s14-public-native-base rst rx prior)))
          (:instance s14-winner-pc-contact-is-the-cursor-pc
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-winner-age-contact-is-the-cursor-age
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-winner-busy-contact-is-the-cursor-busy
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-winner-fault-contact-is-the-cursor-fault
                     (env (s14-public-native-base rst rx prior)))
          (:instance s14-winner-reset-contact-is-the-sampled-reset
                     (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-winner-native-command-fields s14-snapshot-board-fields
                  s14-winner-frame-nth-of-evaluated-terms
                  (:e s14-winner-frame-contact-pair) (:e s14-snapshot-field-equations)
                  (:e m5d-vg-prior-terms) (:e s14-public-limit-term) (:e svex-var) (:e natp) (:e len) (:e <) (:e nth)
                  (:e mv-nth) (:e zp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-released-running-winner-ce-selects-only-the-two-original-age-seven-slots
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view))
         (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (natp pc) (< pc 104) (integerp age)
                  (equal (car view) 1) (equal (cadr view) 0)
                  (equal (svex-env-lookup "chip/service/n216_7" pre) 1))
      (equal (svex-env-lookup *s14-winner-clock-enable-name* pre)
             (if (and (equal age 7) (or (equal pc 101) (equal pc 102))) 1 0))))
  :hints (("Goal"
    :use ((:instance s14-fitted-winner-command-inputs-come-from-the-actual-old-cursor-and-pins (rst 1))
          (:instance s14-fitted-winner-writes-only-on-pc101-or-pc102-age-seven-with-live-permit (rst 1))
          (:instance s14-event-routed-one-pre (rst 1)))
    :in-theory (union-theories '(s14-winner-public-domain s14-winner-public-gate
                   s14-winner-digital-gate nth (:e nth) (:e zp) (:e binary-+)
                   (:e bitp) (:e equal) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
