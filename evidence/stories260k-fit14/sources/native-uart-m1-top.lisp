(in-package "SV")
(include-book "native-uart-m1-board" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "service-v2" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; The residual checks are exactly the two non-UART conjuncts in M1v2.
; Record shape, pin equality and the empty suffix are proved separately.
(defun s14-m1-v2-effects-and-commits (history records edge rom s)
 (if (endp history) t
  (b* (((mv next effects commit) (acl2::tp-cycle (car history) edge rom s)))
   (and (acl2::tp-v2-effects-okp effects (cadr (car records)))
        (or (not commit) (equal (cadr commit) (acl2::tp-greedy rom (car commit))))
        (s14-m1-v2-effects-and-commits (cdr history) (cdr records) (1+ edge) rom next)))))
(defthmd s14-the-original-m1-v2-record-predicate-is-exactly-pins-effects-and-commits
 (equal (acl2::tp-v2-matches history records edge rom s)
        (and (s14-uart-records-carry-pins records (s14-original-m1-uart-pin-history history edge rom s))
             (s14-m1-v2-effects-and-commits history records edge rom s)))
 :hints (("Goal" :induct (s14-m1-v2-effects-and-commits history records edge rom s)
     :in-theory (union-theories '(s14-m1-v2-effects-and-commits acl2::tp-v2-matches
          s14-uart-records-carry-pins s14-original-m1-uart-pin-history endp
          (:e endp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s14-authentic-board-m1v2-top-reduces-to-the-remaining-effects-and-commit-values
 (b* ((records (acl2::stories260k-board-run-from-reset powerup history))
      (after (s14-public-native-high (s14-native-cold powerup) 0 1)))
  (implies (s14-native-m1-owner-history history after 1 rom (acl2::tp-reset))
     (equal (and (consp records) (equal (car records) '(((:uart-tx . 1)) ((:reset))))
                 (acl2::tp-v2-matches history (cdr records) 1 rom (acl2::tp-reset)))
            (s14-m1-v2-effects-and-commits history (cdr records) 1 rom (acl2::tp-reset)))))
 :hints (("Goal" :use (s14-original-m1-uart-field-on-the-actual-board-from-arbitrary-powerup
         (:instance s14-the-original-m1-v2-record-predicate-is-exactly-pins-effects-and-commits
           (records (cdr (acl2::stories260k-board-run-from-reset powerup history)))
           (edge 1) (s (acl2::tp-reset))))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
