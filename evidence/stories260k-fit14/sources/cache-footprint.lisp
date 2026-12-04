(in-package "ACL2")
(include-book "cache-ram" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (in-theory (disable tp-run-plan tp-run-block tp-transaction tp-decode tp-count tp-value tp-read
                           tp-args tp-write tp-address tp-index tp-get tp-plan
                           tp-layers tp-position tp-head m5d-plan-split (tau-system)
                           m5d-key m5d-lookup m5d-agree m5d-agree-necc
                           m5d-head-only-write m5d-same-write-kills-difference)))
(defun m5d-plan-transfer (plan dirty)
  (if (atom plan) (cons t dirty)
    (let ((one (m5d-block-transfer (tp-count (car plan)) (car plan) dirty)))
      (and (car one) (m5d-plan-transfer (cdr plan) (cdr one))))))

(defun m5d-plan-ind (plan dirty a b rom tape)
  (if (atom plan) (list dirty a b)
    (let* ((blk (car plan)) (n (tp-count blk)))
      (m5d-plan-ind (cdr plan) (cdr (m5d-block-transfer n blk dirty))
                    (tp-run-block n blk a rom tape) (tp-run-block n blk b rom tape) rom tape))))
(defthm m5d-checked-plan-transfer
  (implies (and (m5d-agree dirty a b) (car (m5d-plan-transfer plan dirty)))
           (m5d-agree (cdr (m5d-plan-transfer plan dirty))
                      (tp-run-plan plan a rom tape) (tp-run-plan plan b rom tape)))
  :hints (("Goal" :induct (m5d-plan-ind plan dirty a b rom tape) :in-theory (enable tp-run-plan))
          ("Subgoal *1/2" :use ((:instance m5d-block-read-before-write
                                   (block (car plan)) (n (tp-count (car plan)))))))
  :rule-classes nil)

(defun m5d-block-only-writes (n block dirty)
  (if (zp n) t
    (and (member-equal (m5d-dest-key (tp-decode block (- (tp-count block) n))) dirty)
         (m5d-block-only-writes (1- n) block dirty))))
(defun m5d-plan-only-writes (plan dirty)
  (if (atom plan) t
    (and (m5d-block-only-writes (tp-count (car plan)) (car plan) dirty)
         (m5d-plan-only-writes (cdr plan) dirty))))
(local (defthm m5d-destination-bound
  (equal (m5d-key (nth 2 (tp-transaction decoded a rom tape))) (m5d-dest-key decoded))
  :hints (("Goal" :in-theory (enable tp-transaction m5d-dest-key)))))
(local (defthm m5d-only-writes-preserve-agreement
  (implies (and (m5d-agree dirty a b) (m5d-block-only-writes n block dirty))
           (m5d-agree dirty (tp-run-block n block a rom tape) b))
  :hints (("Goal" :induct (tp-run-block n block a rom tape)
                  :expand ((m5d-block-only-writes n block dirty))
                  :in-theory (e/d (tp-run-block m5d-head-only-write) (m5d-dest-key member-equal))))))
(defthm m5d-checked-writes
  (implies (and (m5d-agree dirty a b) (m5d-plan-only-writes plan dirty))
           (m5d-agree dirty (tp-run-plan plan a rom tape) b))
  :hints (("Goal" :induct (tp-run-plan plan a rom tape) :in-theory (enable tp-run-plan)))
  :rule-classes nil)
(defun m5d-local-dims (dims)
  (if (atom dims) t
    (and (or (integerp (car dims)) (member-eq (car dims) '(i j k)))
         (m5d-local-dims (cdr dims)))))
(defun m5d-local-args (args)
  (if (atom args) t
    (let ((arg (car args)))
      (and (or (atom arg) (member-eq (car arg) '(:rom :tape)) (m5d-local-dims (cdr arg)))
           (m5d-local-args (cdr args))))))
(defun m5d-local-body (body)
  (if (atom body) t
     (and (m5d-local-dims (cdr (cadar body)))
          (m5d-local-args (cddar body)) (m5d-local-body (cdr body)))))
(defun m5d-canonical-block (block) (list (car block) (cadr block) 0 0))
(defun m5d-canonical-plan (plan)
  (if (atom plan) nil (cons (m5d-canonical-block (car plan)) (m5d-canonical-plan (cdr plan)))))
(local (defthm m5d-get-context
  (implies (member-eq sym '(i j k))
           (equal (tp-get sym (list* (cons 'ell ell) (cons 'pos pos) env)) (tp-get sym env)))
  :hints (("Goal" :in-theory (enable tp-get)))))
(local (defthm m5d-local-indices
  (implies (m5d-local-dims xs)
           (equal (tp-indices xs (list* (cons 'ell ell) (cons 'pos pos) env))
                  (tp-indices xs env)))
  :hints (("Goal" :in-theory (enable tp-index)))))
(local (defthm m5d-local-address
  (implies (and (m5d-local-dims (cdr x)) (not (eq (car x) :rom)))
           (equal (tp-address x (list* (cons 'ell ell) (cons 'pos pos) env))
                  (tp-address x env)))
  :hints (("Goal" :in-theory (enable tp-address)))))
(local (defthm m5d-local-operands-clean
  (implies (m5d-local-args args)
           (equal (m5d-clean-inputs args (list* (cons 'ell ell) (cons 'pos pos) env) dirty)
                  (m5d-clean-inputs args env dirty)))
  :hints (("Goal" :induct (m5d-local-args args) :in-theory (enable member-equal)))))
(local (defthm m5d-local-at-n
  (implies (m5d-local-body body)
           (and (m5d-local-dims (cdr (cadr (nth i body))))
                (m5d-local-args (cddr (nth i body)))))
  :hints (("Goal" :induct (nth i body)))))
; Destinations in the executable program are always writable RAM, never ROM.
(defun m5d-ram-dests (body)
  (if (atom body) t (and (not (eq (car (cadar body)) :rom)) (m5d-ram-dests (cdr body)))))
(local (defthm m5d-ram-dests-nth
  (implies (m5d-ram-dests body) (not (eq (car (cadr (nth i body))) :rom)))
  :hints (("Goal" :induct (nth i body)))))
(defun m5d-canonicalizable (plan)
  (if (atom plan) t
    (and (m5d-local-body (cadar plan)) (m5d-ram-dests (cadar plan)) (m5d-canonicalizable (cdr plan)))))
(local (defthm m5d-canonical-count
  (equal (tp-count (m5d-canonical-block block)) (tp-count block))
  :hints (("Goal" :in-theory (enable tp-count)))))
(local (defthm m5d-canonical-dest
  (implies (and (m5d-local-body (cadr block)) (m5d-ram-dests (cadr block)))
    (equal (m5d-dest-key (tp-decode (m5d-canonical-block block) n))
           (m5d-dest-key (tp-decode block n))))
  :hints (("Goal" :in-theory (enable tp-decode m5d-dest-key)))))
(local (defthm m5d-canonical-inputs
  (implies (m5d-local-body (cadr block))
    (equal (m5d-clean-inputs (cddar (tp-decode (m5d-canonical-block block) n))
                             (cadr (tp-decode (m5d-canonical-block block) n)) dirty)
           (m5d-clean-inputs (cddar (tp-decode block n)) (cadr (tp-decode block n)) dirty)))
  :hints (("Goal" :in-theory (e/d (tp-decode) (m5d-clean-inputs))))))
(local (in-theory (disable m5d-dest-key m5d-clean-inputs m5d-canonical-block
                           m5d-local-body m5d-ram-dests member-equal)))
(local (defthm m5d-canonical-block-transfer
  (implies (and (m5d-local-body (cadr block)) (m5d-ram-dests (cadr block)))
           (equal (m5d-block-transfer n (m5d-canonical-block block) dirty)
                  (m5d-block-transfer n block dirty)))
  :hints (("Goal" :induct (m5d-block-transfer n block dirty)
                  :expand ((m5d-block-transfer n (m5d-canonical-block block) dirty))))))
(local (defthm m5d-canonical-writes-block
  (implies (and (m5d-local-body (cadr block)) (m5d-ram-dests (cadr block)))
           (equal (m5d-block-only-writes n (m5d-canonical-block block) dirty)
                  (m5d-block-only-writes n block dirty)))
  :hints (("Goal" :induct (m5d-block-only-writes n block dirty)
                  :expand ((m5d-block-only-writes n (m5d-canonical-block block) dirty))))))
(defthm m5d-canonical-transfer
  (implies (m5d-canonicalizable plan)
           (equal (m5d-plan-transfer (m5d-canonical-plan plan) dirty)
                  (m5d-plan-transfer plan dirty)))
  :hints (("Goal" :induct (m5d-plan-transfer plan dirty) :in-theory (disable m5d-block-transfer)))
  :rule-classes nil)
(defthm m5d-canonical-writes
  (implies (m5d-canonicalizable plan)
           (equal (m5d-plan-only-writes (m5d-canonical-plan plan) dirty) (m5d-plan-only-writes plan dirty)))
  :hints (("Goal" :induct (m5d-canonical-plan plan) :in-theory (disable m5d-block-only-writes)))
  :rule-classes nil)
