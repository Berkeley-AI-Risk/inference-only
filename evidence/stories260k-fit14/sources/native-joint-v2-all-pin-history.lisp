; Induct over all legal pins from the compulsory physical reset.
(in-package "SV")

(include-book "native-joint-v2-legal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-reduction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-v2-a-legal-history-head-is-exactly-two-binary-pins
   (implies (and (consp history) (acl2::tp-pins-p history))
     (and (equal (car history) (list (caar history) (cadar history)))
          (bitp (caar history)) (bitp (cadar history))
          (acl2::tp-pins-p (cdr history))))
   :hints (("Goal"
     :cases ((consp (cddar history)))
     :expand ((acl2::tp-pins-p history) (len (car history)) (len (cdar history))
              (len (cddar history)) (true-listp (car history))
              (true-listp (cdar history)) (true-listp (cddar history)))
     :in-theory (union-theories '(len true-listp (:type-prescription len) (:e len) (:e equal) (:e endp)
           (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-v2-all-legal-pins-preserve-the-selected-clock-history
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (acl2::tp-pins-p history) (s14-v2-complete-prefix-p powerup prefix))
      (s14-v2-prefix-selected-history-p :x history rom prefix)))
  :hints (("Goal"
    :induct (s14-v2-prefix-selected-history-p :x history (acl2::stories260k-fixed-rom) prefix)
    :in-theory (union-theories '(s14-v2-prefix-selected-history-p
         (:induction s14-v2-prefix-selected-history-p) endp (:e endp))
       (theory 'minimal-theory)))
   ("Subgoal *1/3"
    :use (s14-v2-a-legal-history-head-is-exactly-two-binary-pins
          (:instance s14-v2-legal-pin-proves-the-clock-providers (pins (car history))))
    :in-theory (union-theories '(s14-v2-clock-providers-p car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :expand ((s14-v2-prefix-selected-history-p :x history (acl2::stories260k-fixed-rom) prefix))
    :use (s14-v2-a-legal-history-head-is-exactly-two-binary-pins
          (:instance s14-v2-legal-pin-proves-the-clock-providers (pins (car history)))
          (:instance s14-v2-each-clock-with-its-checked-providers-preserves-the-complete-prefix
             (pins (car history))))
    :in-theory (union-theories '(s14-v2-clock-providers-p endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-v2-every-legal-history-has-the-approved-records-from-physical-reset
  (let* ((rom (acl2::stories260k-fixed-rom))
         (records (acl2::stories260k-board-run-from-reset powerup history)))
    (implies (acl2::tp-pins-p history)
      (and (consp records) (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom (acl2::tp-reset)))))
  :hints (("Goal"
    :use (s14-v2-compulsory-reset-establishes-the-complete-prefix
          (:instance s14-v2-all-legal-pins-preserve-the-selected-clock-history
             (prefix (s14-v2-prefix-after-compulsory-reset powerup)))
          s14-complete-checked-reset-prefix-supplies-the-approved-fitted-records)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
