(in-package "SV")
(include-book "native-effect-m1-phases" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "observer-read-order" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun s14-fetch-m1-memory-arguments (args)
 (if (endp args) nil
   (if (eq (caar args) :immediate) (s14-fetch-m1-memory-arguments (cdr args))
        (cons (car args) (s14-fetch-m1-memory-arguments (cdr args))))))
(defun s14-fetch-record-reference-reads (args owner)
 (if (endp args) nil (cons (list :read owner (caar args) (cadar args)) (s14-fetch-record-reference-reads (cdr args) owner))))
(local (defthmd s14-fetch-no-arguments-no-reads
 (equal (s14-fetch-record-reference-reads nil owner) nil)
 :hints (("Goal" :in-theory (enable s14-fetch-record-reference-reads)))))
(local (defthmd s14-fetch-public-reference-read-is-a-memory-address-and-value
 (equal (acl2::tp-reads args owner) (s14-fetch-record-reference-reads (s14-fetch-m1-memory-arguments args) owner))
 :hints (("Goal" :induct (len args) :in-theory (enable acl2::tp-reads s14-fetch-record-reference-reads s14-fetch-m1-memory-arguments)))))
(defund s14-fetch-m1-phase-arguments (s rom)
 (let* ((age (nfix (acl2::tp-get :age s))) (tx (s14-m1-effective-txn s rom)) (args (cadr tx))
        (indexed (member-eq (car tx) '(:embed :lut))))
  (s14-fetch-m1-memory-arguments
     (cond ((eql age 0) (if indexed (butlast args 1) args)) ((and (eql age 1) indexed) (last args)) (t nil)))))
(defthmd s14-fetch-original-zero-and-one-clocks-read-only-their-own-addresses-and-values
 (let ((age (nfix (acl2::tp-get :age s))))
  (implies (and (eql (car pins) 1) (acl2::tp-get :plan s) (not (acl2::tp-get :tx s))
      (not (s14-effect-m1-clear-p (s14-m1-received-frame s))) (or (equal age 0) (equal age 1)))
     (and (equal (mv-nth 1 (acl2::tp-cycle pins edge rom s))
                 (s14-fetch-record-reference-reads (s14-fetch-m1-phase-arguments s rom) (acl2::tp-get :owner s)))
          (equal (mv-nth 2 (acl2::tp-cycle pins edge rom s)) nil))))
 :hints (("Goal" :use s14-original-running-reference-observes-only-its-phase-and-cannot-prematurely-commit
   :in-theory (union-theories '(s14-m1-instruction-effects s14-m1-active-completion-p s14-m1-slot-final-p
        s14-fetch-m1-phase-arguments s14-fetch-public-reference-read-is-a-memory-address-and-value acl2::tp-slot
        s14-fetch-no-arguments-no-reads (:e zp) (:e binary-+) (:e s14-fetch-record-reference-reads) (:e s14-fetch-m1-memory-arguments))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
; A separate source obligation for each operand position. The row comes from
; its actual fitted register/primitive Q and the address on its physical port.
(defun s14-fetch-each-argument-routed-p (roles rows args)
 (if (endp roles) (endp args)
  (let ((row (assoc-eq (s14-role-name (car roles)) rows)))
   (if (not row) (s14-fetch-each-argument-routed-p (cdr roles) rows args)
     (and (consp args) (equal (nth 2 row) (caar args)) (equal (nth 3 row) (cadar args))
          (s14-fetch-each-argument-routed-p (cdr roles) rows (cdr args)))))))
(defthmd s14-fetch-measured-banks-matching-each-original-operand-give-the-original-read-sequence
 (implies (s14-fetch-each-argument-routed-p roles rows args)
   (equal (s14-read-operand-events roles rows owner) (s14-fetch-record-reference-reads args owner)))
 :hints (("Goal" :induct (s14-fetch-each-argument-routed-p roles rows args)
   :in-theory (union-theories '(s14-fetch-each-argument-routed-p s14-read-operand-events s14-native-row-read-event
     s14-fetch-record-reference-reads endp (:e endp) car-cons cdr-cons) (theory 'minimal-theory)))))
