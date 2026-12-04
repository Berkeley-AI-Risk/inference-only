(in-package "SV")
(include-book "native-effect-issue-sites" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
; Compare the complete four-valued word for every physical launch contact.
; Truncating an out-of-width or unknown physical observation to a bit cannot pass.
(defun s14-phase-check-each-consumer (names selected)
 (if (endp names) 1
  (s14-effect-when-equal (s14-ordinary-engine-rise (car names)) (if (eq selected (car names)) 1 0)
                         (s14-phase-check-each-consumer (cdr names) selected) 0)))
(defund s14-phase-physical-issue-controls (pc)
 (s14-effect-when-equal (s14-ordinary-issue-guard pc) 1
    (s14-phase-check-each-consumer *s14-ordinary-all-engines* (s14-ordinary-approved-engine pc)) 1))
(defun s14-phase-collect-consumer-proofs (pcs)
 (declare (xargs :mode :program))
 (if (endp pcs) nil
  (b* ((pc (car pcs)) (- (cw "Fitted individual launch contacts PC ~x0 ~x1~%" pc (s14-ordinary-approved-engine pc)))
       (p (s14-public-proof-for-difference (s14-public-bit-difference (s14-phase-physical-issue-controls pc) 1)
                                          *s14-native-cursor-non-exp-mask*)))
   (acons pc p (s14-phase-collect-consumer-proofs (cdr pcs))))))
(make-event (value `(defconst *s14-phase-native-consumer-proofs*
          ',(s14-phase-collect-consumer-proofs (reverse (s14-native-enable-site-range 104))))))
(defun s14-phase-native-consumer-proofs-pass (items)
 (if (endp items) t
  (let ((pc (caar items)))
   (and (s14-snapshot-verified-proof (s14-public-bit-difference (s14-phase-physical-issue-controls pc) 1)
                   *s14-native-cursor-non-exp-mask* (cdar items))
        (s14-phase-native-consumer-proofs-pass (cdr items))))))
(assert-event (and (equal (strip-cars *s14-phase-native-consumer-proofs*) (reverse (s14-native-enable-site-range 104)))
                   (s14-phase-native-consumer-proofs-pass *s14-phase-native-consumer-proofs*)))
(local (defthmd s14-phase-list-includes-consumer-proof
 (implies (and (s14-phase-native-consumer-proofs-pass items) (member-equal pc (strip-cars items)))
   (s14-snapshot-verified-proof (s14-public-bit-difference (s14-phase-physical-issue-controls pc) 1)
      *s14-native-cursor-non-exp-mask* (cdr (assoc-equal pc items))))
 :hints (("Goal" :induct (len items) :in-theory (union-theories '((:induction len) s14-phase-native-consumer-proofs-pass
                 member-equal strip-cars assoc-equal endp car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd s14-phase-every-individual-consumer-receives-its-real-opcode-enable
 (implies (and (member-equal pc (reverse (s14-native-enable-site-range 104))) (svex-env-boolmasks-ok env *s14-native-cursor-non-exp-mask*))
   (equal (svex-eval (s14-phase-physical-issue-controls pc) env) 1))
 :hints (("Goal" :use ((:instance s14-phase-list-includes-consumer-proof (items *s14-phase-native-consumer-proofs*))
      (:instance s14-public-verified-outputs-agree (lhs (s14-phase-physical-issue-controls pc)) (rhs 1)
                      (proof (cdr (assoc-equal pc *s14-phase-native-consumer-proofs*))) (masks *s14-native-cursor-non-exp-mask*)))
   :in-theory (union-theories '((:e strip-cars) (:e s14-phase-native-consumer-proofs-pass) (:e s14-native-enable-site-range)
       (:e reverse) (:e svar-boolmasks-p) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t)))
