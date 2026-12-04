(in-package "SV")
(include-book "native-effect-m1-parked" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-slot-age-wires () (cadr (assoc-eq :age acl2::*s14-native-event-control*)))
(defund s14-effect-slot-age-form () (s14-effect-word-expression (s14-effect-slot-age-wires)))
(assert-event (s14-effect-word-contacts-listed (s14-effect-slot-age-wires)))
(defund s14-effect-outside-issue-p (prior rst rx)
 (not (eql (s14-control-sample :age (s14-public-native-pre prior rst rx)) 2)))
(defund s14-effect-outside-issue-term (term off)
 (s14-effect-when-equal (s14-effect-slot-age-form) 2 off term))
(defthmd s14-effect-classified-age-is-two-iff-the-routed-register-is-two
 (equal (equal (s14-snapshot-classify-strobes val) 2) (equal val 2))
 :hints (("Goal" :in-theory (enable s14-snapshot-classify-strobes))))
(defthmd s14-effect-outside-issue-term-follows-the-actual-age
 (equal (svex-eval (s14-effect-outside-issue-term term off) (s14-public-native-base rst rx prior))
        (if (s14-effect-outside-issue-p prior rst rx) (svex-eval term (s14-public-native-base rst rx prior))
           (svex-eval off (s14-public-native-base rst rx prior))))
 :hints (("Goal" :use ((:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                 (wires (s14-effect-slot-age-wires)))
         (:instance s14-effect-classified-age-is-two-iff-the-routed-register-is-two
            (val (svex-eval (s14-effect-slot-age-form) (s14-public-native-base rst rx prior)))))
   :in-theory (union-theories '(s14-effect-outside-issue-p s14-effect-outside-issue-term s14-effect-slot-age-form
     s14-effect-slot-age-wires s14-control-sample s14-effect-fit-selects-on-real-four-valued-equality
     (:e assoc-equal) (:e s14-effect-word-contacts-listed) (:e car) (:e cdr)
     svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t)))
(defun s14-effect-away-probe-term (wire slow)
 (s14-effect-outside-issue-term (if slow (s14-effect-when-equal (s14-public-pre-contact wire) 0 (s14-effect-post-contact wire) 0)
                           (s14-public-pre-contact wire)) 0))
(defun s14-effect-away-all-checked (pairs slow)
 (if (endp pairs) t
    (and (s14-snapshot-verified-proof (s14-public-bit-difference (s14-effect-away-probe-term (caar pairs) slow) 0)
               *s14-fitted-completion-inputs* (cdar pairs)) (s14-effect-away-all-checked (cdr pairs) slow))))
(defun s14-effect-away-collect (wires slow)
 (declare (xargs :mode :program))
 (if (endp wires) nil
  (let* ((wire (car wires)) (term (s14-effect-away-probe-term wire slow))
         (p (s14-public-proof-for-difference (s14-public-bit-difference term 0) *s14-fitted-completion-inputs*)))
    (acons wire p (s14-effect-away-collect (cdr wires) slow)))))
(make-event (value `(defconst *s14-effect-away-pre-proofs*
        ',(s14-effect-away-collect *s14-effect-engine-pre-probes* nil))))
(make-event (value `(defconst *s14-effect-away-slow-proofs*
        ',(s14-effect-away-collect *s14-effect-engine-slow-probes* t))))
(assert-event (and (equal (strip-cars *s14-effect-away-pre-proofs*) *s14-effect-engine-pre-probes*)
                   (equal (strip-cars *s14-effect-away-slow-proofs*) *s14-effect-engine-slow-probes*)
                   (s14-effect-away-all-checked *s14-effect-away-pre-proofs* nil)
                   (s14-effect-away-all-checked *s14-effect-away-slow-proofs* t)))
