(in-package "SV")
(include-book "native-effect-ordinary-strobes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-event-no-typing-mask-is-automatic
 (svex-env-boolmasks-ok env nil)
 :hints (("Goal" :use ((:instance svex-env-check-boolmasks-correct (boolmasks nil)))
   :in-theory (enable svex-env-check-boolmasks)))))
(defun s14-phase-alias-wires (name formal)
 (cadr (assoc-equal (if formal (concatenate 'string "formal/" name) name) acl2::*s14-physical-issue-pins*)))
(defun s14-phase-alias-proof (name lemma)
 (declare (xargs :mode :program))
 (b* ((a (s14-phase-alias-wires name nil)) (b (s14-phase-alias-wires name t))
      (lhs (s14-effect-word-expression a)) (rhs (s14-effect-word-expression b))
      (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
  `(progn
    (assert-event (and (equal (len (s14-phase-alias-wires ,name nil)) (len (s14-phase-alias-wires ,name t)))
         (posp (len (s14-phase-alias-wires ,name nil)))
         (s14-effect-word-contacts-listed (s14-phase-alias-wires ,name nil)) (s14-effect-word-contacts-listed (s14-phase-alias-wires ,name t))))
    (defthmd ,lemma
      (let ((pre (s14-public-native-pre prior rst rx)))
        (equal (s14-issued-connected-word ,name pre) (s14-issued-pin-word ,name pre)))
      :hints (("Goal" :use
       ((:instance s14-public-verified-outputs-agree (lhs (s14-effect-word-expression (s14-phase-alias-wires ,name nil)))
                    (rhs (s14-effect-word-expression (s14-phase-alias-wires ,name t)))
                    (proof ',proof) (masks nil) (env (s14-public-native-base rst rx prior)))
        (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                     (wires (s14-phase-alias-wires ,name nil)))
        (:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                     (wires (s14-phase-alias-wires ,name t))))
       :in-theory (union-theories '(s14-issued-connected-word s14-issued-pin-word (:e acl2::string-append) (:e binary-append)
            (:e s14-phase-alias-wires) (:e assoc-equal) (:e car) (:e cdr) (:e s14-effect-word-expression)
            (:e s14-effect-word-contacts-listed) (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
            (:e svar-boolmasks-p) s14-event-no-typing-mask-is-automatic)
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))))
(make-event (value (s14-phase-alias-proof "simple-issue-enable" 's14-phase-every-simple-ff-enable-agrees-with-its-fitted-driver)))
(make-event (value (s14-phase-alias-proof "mult_89052_0_s/issue-enable" 's14-phase-lower-dsp-enable-agrees-with-its-fitted-driver)))
(make-event (value (s14-phase-alias-proof "mult_89053_0_s/issue-enable" 's14-phase-upper-dsp-enable-agrees-with-its-fitted-driver)))
(make-event (value (s14-phase-alias-proof "w10/u_direct_signed/w10_product_0_s/issue-enable" 's14-phase-trained-dsp-enable-agrees-with-its-fitted-driver)))
(defthmd s14-original-fitted-board-cannot-report-a-false-primitive-enable-disagreement
 (equal (s14-check-terminal-aliases *s14-physical-strobe-fields* (s14-public-native-pre prior rst rx) post) nil)
 :hints (("Goal" :in-theory (union-theories '(s14-check-terminal-aliases
      s14-phase-every-simple-ff-enable-agrees-with-its-fitted-driver s14-phase-lower-dsp-enable-agrees-with-its-fitted-driver
      s14-phase-upper-dsp-enable-agrees-with-its-fitted-driver s14-phase-trained-dsp-enable-agrees-with-its-fitted-driver
      (:e car) (:e cdr) (:e endp) (:e binary-append)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
