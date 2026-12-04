(in-package "SV")

(include-book "native-intake-ordinary-q" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-arithmetic-registers" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-intake-tape-response-field* '(nil ("tape_ram" . "bp_reg_sync") 9))

(defun s14-intake-tape-response (prior)
  (s14-scratch-base-register-word *s14-intake-tape-response-field* prior))

(local (defthmd s14-intake-tape-no-masks
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
           :in-theory (enable svex-env-check-boolmasks)))))

(make-event
 (let* ((left (s14-arithmetic-source-word "tape"))
        (right (s14-public-previous-term *s14-intake-tape-response-field*))
        (proof (s14-public-proof-for-difference (s14-public-bit-difference left right) nil)))
   (value
    `(local (defthmd s14-intake-tape-contact-is-the-delayed-response-form
       (equal (svex-eval (s14-arithmetic-source-word "tape") env)
              (svex-eval (s14-public-previous-term *s14-intake-tape-response-field*) env))
       :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                    (lhs (s14-arithmetic-source-word "tape"))
                                    (rhs (s14-public-previous-term *s14-intake-tape-response-field*))
                                    (proof ',proof) (masks nil)))
                :in-theory (union-theories '(s14-intake-tape-no-masks
                                            (:e s14-arithmetic-source-word)
                                            (:e s14-public-previous-term) (:e svar-boolmasks-p)
                                            (:e s14-public-bit-difference)
                                            (:e s14-snapshot-verified-proof))
                                          (theory 'minimal-theory))
                :do-not-induct t)))))))

(defthmd s14-intake-tape-operand-contact-reads-the-real-response-register
  (equal (svex-eval (s14-arithmetic-source-word "tape") (s14-public-native-base 1 rx prior))
         (s14-intake-tape-response prior))
  :hints (("Goal"
           :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field
                            (field *s14-intake-tape-response-field*) (rst 1))
                 (:instance s14-intake-tape-contact-is-the-delayed-response-form
                            (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories '(s14-intake-tape-response s14-scratch-base-register-word
                                       (:e s14-public-register-key) (:e s14-machine-tables)
                                       (:e svar-fix) (:e svex-env-boundp) (:e natp) (:e equal)
                                       (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defund s14-intake-tape-hold-miter ()
  (s14-arithmetic-select
   (s14-arithmetic-live-at 0 1)
   (s14-public-bit-difference (s14-public-risen-term *s14-intake-tape-response-field*)
                              (s14-public-previous-term *s14-intake-tape-response-field*))
   0))

(make-event
 (let ((proof (s14-public-proof-for-difference (s14-intake-tape-hold-miter) nil)))
   (value
    `(local (defthmd s14-intake-tape-hold-miter-vanishes
       (equal (svex-eval (s14-intake-tape-hold-miter) env) 0)
       :hints (("Goal"
                :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                                 (term (s14-intake-tape-hold-miter)) (bools nil) (proof ',proof)))
                :in-theory (union-theories '(s14-intake-tape-no-masks
                                            (:e s14-intake-tape-hold-miter) (:e svar-boolmasks-p)
                                            (:e s14-snapshot-verified-proof))
                                          (theory 'minimal-theory))
                :do-not-induct t)))))))

(local (defthmd s14-intake-tape-eval-width
  (equal (svex-eval (s14-public-limit-term 9 rhs) env)
         (4vec-concat 9 (svex-eval rhs env) 0))
  :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-intake-tape-risen-form-reads-the-real-response-register
  (implies (bitp rx)
           (equal (svex-eval (s14-public-risen-term *s14-intake-tape-response-field*)
                             (s14-public-native-base 1 rx prior))
                  (s14-intake-tape-response (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
           :use ((:instance s14-public-fitted-register-on-the-real-rising-edge
                            (rst 1) (name (cadr *s14-intake-tape-response-field*))))
           :in-theory (union-theories '(s14-intake-tape-response s14-scratch-base-register-word
                                       s14-public-risen-term s14-intake-tape-eval-width
                                       (:e bitp) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s14-intake-tape-response-holds-across-the-real-age-one-clock
  (implies (and (bitp rx)
                (equal (svex-eval (s14-arithmetic-live-at 0 1)
                                  (s14-public-native-base 1 rx prior)) 1))
           (equal (s14-intake-tape-response (s14-public-native-high prior 1 rx))
                  (s14-intake-tape-response prior)))
  :hints (("Goal"
           :use ((:instance s14-intake-tape-hold-miter-vanishes (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-tape-risen-form-reads-the-real-response-register)
                 (:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field
                            (field *s14-intake-tape-response-field*) (rst 1))
                 (:instance s14-arithmetic-eval-case-select
                            (guard (s14-arithmetic-live-at 0 1))
                            (set (s14-public-bit-difference
                                  (s14-public-risen-term *s14-intake-tape-response-field*)
                                  (s14-public-previous-term *s14-intake-tape-response-field*)))
                            (unset 0) (env (s14-public-native-base 1 rx prior))))
           :in-theory (union-theories '(s14-intake-tape-hold-miter s14-intake-tape-response
                                       s14-scratch-base-register-word
                                       s14-public-bit-difference-means-unequal
                                       (:e s14-public-register-key) (:e s14-machine-tables)
                                       (:e svar-fix) (:e svex-env-boundp) (:e bitp) (:e natp)
                                       (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s14-intake-tape-operand-at-issue-is-the-captured-age-one-word
  (let ((before (s14-public-native-base 1 rx prior))
        (after (s14-public-native-base 1 next-rx (s14-public-native-high prior 1 rx))))
    (implies (and (bitp rx)
                  (equal (svex-eval (s14-arithmetic-live-at 0 1) before) 1))
             (equal (s14-fast-role-value :tape (s14-fast-age-two-payload after))
                    (s14-fast-role-value :tape (s14-fast-age-two-payload before)))))
  :hints (("Goal"
           :use (s14-intake-tape-response-holds-across-the-real-age-one-clock
                 s14-intake-tape-operand-contact-reads-the-real-response-register
                 (:instance s14-intake-tape-operand-contact-reads-the-real-response-register
                            (prior (s14-public-native-high prior 1 rx)) (rx next-rx))
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field "tape") (env (s14-public-native-base 1 rx prior)))
                 (:instance s14-intake-packed-source-field-is-the-fitted-contact
                            (field "tape")
                            (env (s14-public-native-base 1 next-rx
                                   (s14-public-native-high prior 1 rx)))))
           :in-theory (union-theories '(s14-fast-role-value s14-role-name
                                       (:e s14-delivery-packed-field-layout)
                                       (:e assoc-equal) (:e consp) (:e equal) (:e car) (:e cdr))
                                     (theory 'minimal-theory))
           :do-not-induct t)))
