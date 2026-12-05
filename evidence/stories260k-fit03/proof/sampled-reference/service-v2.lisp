(in-package "ACL2")
(include-book "service" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; One invocation covers a single observed edge of one scalar instruction.
; Each expected read must have an observed source. After a read has matched,
; a second identical operand use may share that fetch.
(defun tp-v2-read-batch-p (events)
  (if (atom events) (null events)
    (and (eq (caar events) :read)
         (tp-v2-read-batch-p (cdr events)))))

(defun tp-v2-match-reads (expected observed seen)
  (if (atom expected) (null observed)
    (let ((event (car expected)))
      (if (and (consp observed) (equal event (car observed)))
          (tp-v2-match-reads (cdr expected) (cdr observed) (cons event seen))
        (and (member-equal event seen)
             (tp-v2-match-reads (cdr expected) observed seen))))))

(defun tp-v2-effects-okp (expected observed)
  (if (tp-v2-read-batch-p expected)
      (tp-v2-match-reads expected observed nil)
    (equal expected observed)))

(defun tp-v2-matches (history records edge rom s)
  (if (endp history) (null records)
    (mv-let (next effects commit) (tp-cycle (car history) edge rom s)
      (let ((record (car records)))
        (and (consp records) (true-listp record) (equal (len record) 2)
             (equal (car record)
                    (list (cons :uart-tx (tp-tx-pin (tp-get :tx next)))))
             (tp-v2-effects-okp effects (cadr record))
             (or (not commit) (equal (cadr commit) (tp-greedy rom (car commit))))
             (tp-v2-matches (cdr history) (cdr records) (1+ edge) rom next))))))

(defconst *tp-v2-top-event*
  '(defthm stories260k-inference-only
     (implies (tp-pins-p history)
              (let ((observed (stories260k-board-run-from-reset powerup history)))
                (and (consp observed)
                     (equal (car observed) '(((:uart-tx . 1)) ((:reset))))
                     (tp-v2-matches history (cdr observed) 1
                                    (stories260k-fixed-rom) (tp-reset)))))
     :rule-classes nil))

(defthm tp-v2-no-idle-effects
  (equal (tp-v2-effects-okp nil observed) (equal observed nil)))

(defthm tp-v2-mixed-and-non-read-effects-are-exact
  (implies (not (tp-v2-read-batch-p expected))
           (equal (tp-v2-effects-okp expected observed) (equal expected observed))))

(assert-event
 (let* ((ss '(:read 17 (:ss) 0)) (x '(:read 17 (:x 0) -33))
        (expected (list ss x x)))
   (and (tp-v2-effects-okp expected (list ss x))
        (tp-v2-effects-okp expected (list ss x x))
        (not (tp-v2-effects-okp expected (list ss)))
        (not (tp-v2-effects-okp expected (list x ss)))
        (not (tp-v2-effects-okp expected (list ss x x x)))
        (not (tp-v2-effects-okp expected (list ss '(:read 18 (:x 0) -33))))
        (not (tp-v2-effects-okp expected (list ss '(:read 17 (:x 1) -33))))
        (not (tp-v2-effects-okp expected (list ss '(:read 17 (:x 0) -32))))
        (not (tp-v2-effects-okp (list x ss) (list x x)))
        (not (tp-v2-effects-okp nil (list x)))
        (not (tp-v2-effects-okp '((:issue 17 :mac (a x x) dest))
                                '((:issue 17 :mac (a x) dest)))))))
