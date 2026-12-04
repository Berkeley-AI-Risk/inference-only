; At every original TP-ENGINE prefix, scratch and scalar operands at a
; nonempty decoded slot have acquired a definition on an earlier retired
; instruction. The initial RAM, reference weights and token tape are arbitrary.
(in-package "ACL2")

(include-book "native-scratch-defined-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "native-scratch-cold-plans" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(include-book "engine-numerical" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s14-scratch-get-after-put-of-key
 (equal (acl2::tp-get key (put-assoc-equal idx v ram)) (if (equal key idx) v (acl2::tp-get key ram)))
 :hints (("Goal" :induct (put-assoc-equal idx v ram) :in-theory (enable acl2::tp-get)))))

(local (defthmd s14-scratch-get-after-engine-set
 (equal (acl2::tp-get key (acl2::tp-set idx val s)) (if (equal key idx) val (acl2::tp-get key s)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-set s14-scratch-get-after-put-of-key) (theory 'minimal-theory))))))

(defun s14-cold-operating-plan (p n marks)
 (if (endp p) (equal n 0)
  (let* ((block (car p)) (num (tp-count block)) (remaining (- num n)) (r (s14-cold-block remaining block marks)))
   (and (m5d-positive-blocks p) (natp n) (< n num) (car r) (car (s14-cold-plan (cdr p) (cdr r)))))))

(local (defthmd s14-cold-pure-plan-at-its-first-real-instruction
 (implies (m5d-positive-blocks p) (iff (s14-cold-operating-plan p 0 marks) (car (s14-cold-plan p marks))))
 :hints (("Goal" :cases ((consp p)) :expand ((s14-cold-plan p marks) (s14-cold-plan nil marks) (m5d-positive-blocks p))
  :in-theory (e/d (s14-cold-operating-plan) (tp-count s14-cold-block s14-cold-plan m5d-positive-blocks))))))

(defun s14-cold-advance-block (p n)
 (equal (1+ n) (tp-count (car p))))

(defun s14-cold-cursor-progress-plan (p n) (if (s14-cold-advance-block p n) (cdr p) p))

(defun s14-cold-cursor-progress-index (p n) (if (s14-cold-advance-block p n) 0 (1+ n)))

(local (defthmd s14-cold-peel-one-positive-instruction
 (let ((dec (tp-decode block (- (tp-count block) left))))
   (implies (posp left) (equal (s14-cold-block left block marks)
    (and (s14-ready-scratch-args (cddar dec) (cadr dec) marks)
      (s14-cold-block (1- left) block (s14-marks-after-instruction dec marks))))))
 :hints (("Goal" :expand ((s14-cold-block left block marks))
 :in-theory (e/d (s14-marks-after-instruction) (s14-cold-block tp-decode tp-count
   s14-outside-scratch tp-address s14-mark-word s14-ready-scratch-args))))))

(local (defthmd s14-cold-live-instruction-supplies-its-defined-sources
 (let* ((dec (tp-decode (car p) n)))
 (implies (and (consp p) (s14-cold-operating-plan p n marks))
        (s14-ready-scratch-args (cddar dec) (cadr dec) marks)))
 :hints (("Goal" :use ((:instance s14-cold-peel-one-positive-instruction (left (- (tp-count (car p)) n)) (block (car p)))) :expand ((m5d-positive-blocks p))
  :in-theory (e/d (s14-cold-operating-plan) (s14-cold-block s14-cold-plan tp-count tp-decode m5d-positive-blocks
     s14-mark-word s14-ready-scratch-args s14-outside-scratch tp-address)) :do-not-induct t))))

(local (defthmd s14-cold-inactive-block
 (equal (s14-cold-block 0 block marks) (cons t marks))
 :hints (("Goal" :expand ((s14-cold-block 0 block marks))))))

(local (defthmd s14-cold-staying-in-block
 (let ((dec (tp-decode (car p) n)))
  (implies (and (consp p) (s14-cold-operating-plan p n marks) (not (equal (1+ n) (tp-count (car p)))))
    (s14-cold-operating-plan p (1+ n) (s14-marks-after-instruction dec marks))))
 :hints (("Goal" :use ((:instance s14-cold-peel-one-positive-instruction (left (- (tp-count (car p)) n)) (block (car p))))
 :expand ((m5d-positive-blocks p))
 :in-theory (e/d (s14-cold-operating-plan)
  (s14-marks-after-instruction s14-cold-block s14-cold-plan m5d-positive-blocks tp-count tp-decode s14-ready-scratch-args)) :do-not-induct t))))

(local (defthmd s14-cold-advancing-to-next-block
 (let ((dec (tp-decode (car p) n)))
  (implies (and (consp p) (s14-cold-operating-plan p n marks) (equal (1+ n) (tp-count (car p))))
    (s14-cold-operating-plan (cdr p) 0 (s14-marks-after-instruction dec marks))))
 :hints (("Goal" :use ((:instance s14-cold-peel-one-positive-instruction (left 1) (block (car p)))
    (:instance s14-cold-pure-plan-at-its-first-real-instruction (p (cdr p)) (marks (s14-marks-after-instruction (tp-decode (car p) n) marks))))
 :expand ((s14-cold-operating-plan p n marks) (m5d-positive-blocks p))
 :in-theory (e/d (s14-cold-inactive-block)
  (s14-marks-after-instruction s14-cold-block s14-cold-plan s14-cold-operating-plan m5d-positive-blocks tp-count tp-decode s14-ready-scratch-args)) :do-not-induct t))))

(local (defthmd s14-cold-retiring-one-original-slot-preserves-remainder
 (let* ((dec (tp-decode (car p) n)))
  (implies (and (consp p) (s14-cold-operating-plan p n marks))
     (s14-cold-operating-plan (s14-cold-cursor-progress-plan p n) (s14-cold-cursor-progress-index p n)
                        (s14-marks-after-instruction dec marks))))
 :hints (("Goal" :use (s14-cold-staying-in-block s14-cold-advancing-to-next-block)
  :in-theory (union-theories '(s14-cold-cursor-progress-plan s14-cold-cursor-progress-index s14-cold-advance-block)
                 (theory 'minimal-theory))))))

(defun s14-cold-current-decode (s) (tp-decode (car (tp-get :plan s)) (nfix (tp-get :index s))))

(defun s14-cold-actual-instruction-markers (marks rom s)
 (if (sv::s14-scratch-original-write-clock rom s) (s14-marks-after-instruction (s14-cold-current-decode s) marks) marks))

(defun s14-cold-current-cursor-ready (s marks)
 (s14-cold-operating-plan (tp-get :plan s) (nfix (tp-get :index s)) marks))

(local (defthmd s14-cold-engine-plan-index-transition
 (let* ((next (mv-nth 0 (tp-engine rom s))) (p (tp-get :plan s)) (n (nfix (tp-get :index s)))
        (writing (sv::s14-scratch-original-write-clock rom s)))
  (and (equal (tp-get :plan next) (if writing (s14-cold-cursor-progress-plan p n) p))
       (equal (nfix (tp-get :index next)) (if writing (s14-cold-cursor-progress-index p n) n))))
 :hints (("Goal" :in-theory (union-theories '(sv::s14-scratch-original-txn sv::s14-scratch-original-write-clock tp-engine tp-reply
     s14-scratch-get-after-engine-set s14-cold-cursor-progress-plan s14-cold-cursor-progress-index s14-cold-advance-block
      mv-nth (:e mv-nth) (:e equal) (:e zp) (:e nth) car-cons cdr-cons nfix) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-cold-safety-advances-at-every-original-engine-clock
 (implies (and (consp (tp-get :plan s)) (s14-cold-current-cursor-ready s marks))
  (s14-cold-current-cursor-ready (mv-nth 0 (tp-engine rom s)) (s14-cold-actual-instruction-markers marks rom s)))
 :hints (("Goal" :use ((:instance s14-cold-retiring-one-original-slot-preserves-remainder
          (p (tp-get :plan s)) (n (nfix (tp-get :index s)))))
 :in-theory (union-theories '(s14-cold-current-cursor-ready s14-cold-actual-instruction-markers s14-cold-current-decode
     s14-cold-engine-plan-index-transition) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-cold-original-prefix (edges rom s marks)
 (declare (xargs :measure (nfix edges)))
 (if (or (zp edges) (endp (tp-get :plan s))) (list s marks)
  (b* (((mv s1 & &) (tp-engine rom s)))
   (s14-cold-original-prefix (1- edges) rom s1 (s14-cold-actual-instruction-markers marks rom s)))))

(local (defthmd s14-cold-every-prefix-preserves-the-original-cursor
 (let ((out (s14-cold-original-prefix edges rom s marks)))
  (implies (s14-cold-current-cursor-ready s marks) (s14-cold-current-cursor-ready (car out) (cadr out))))
 :hints (("Goal" :induct (s14-cold-original-prefix edges rom s marks)
 :in-theory (union-theories '(s14-cold-original-prefix s14-cold-safety-advances-at-every-original-engine-clock
     car-cons cdr-cons endp) (theory 'minimal-theory))))))

(defthmd s14-cold-initial-state-for-all-accepted-original-plans
 (implies (and (natp start) (posp count) (<= (+ start count) 128) (equal (tp-get :plan s) (tp-plan start count))
               (equal (nfix (tp-get :index s)) 0))
   (s14-cold-current-cursor-ready s nil))
 :hints (("Goal" :use (s14-every-nonempty-original-plan-reads-ordinary-scratch-only-after-it-writes-it
            (:instance m5d-generated-plan-contains-only-live-blocks (pos start) (n count)))
 :in-theory (union-theories '(s14-cold-current-cursor-ready s14-cold-pure-plan-at-its-first-real-instruction) (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-cold-one-ready-operand
 (implies (and (s14-ready-scratch-args args env marks) (member-equal arg args) (consp arg) (not (s14-outside-scratch (car arg))))
     (s14-word-defined (tp-address arg env) marks))
 :hints (("Goal" :induct (len args) :in-theory (e/d (s14-ready-scratch-args member-equal) (s14-outside-scratch s14-word-defined tp-address))))))

(defthmd s14-every-actual-ordinary-original-m1-fetch-is-defined-before-it-reads
 (let* ((out (s14-cold-original-prefix edges rom s nil)) (now (car out)) (marks (cadr out)) (dec (s14-cold-current-decode now)))
  (implies (and (natp start) (posp count) (<= (+ start count) 128) (equal (tp-get :plan s) (tp-plan start count))
    (equal (nfix (tp-get :index s)) 0) (consp (tp-get :plan now)) (member-equal arg (cddar dec))
    (consp arg) (not (s14-outside-scratch (car arg))))
   (s14-word-defined (tp-address arg (cadr dec)) marks)))
 :hints (("Goal" :use (s14-cold-initial-state-for-all-accepted-original-plans
    (:instance s14-cold-every-prefix-preserves-the-original-cursor (marks nil))
    (:instance s14-cold-live-instruction-supplies-its-defined-sources
       (p (tp-get :plan (car (s14-cold-original-prefix edges rom s nil))))
       (n (nfix (tp-get :index (car (s14-cold-original-prefix edges rom s nil)))))
       (marks (cadr (s14-cold-original-prefix edges rom s nil))))
    (:instance s14-cold-one-ready-operand
      (args (cddar (s14-cold-current-decode (car (s14-cold-original-prefix edges rom s nil)))))
      (env (cadr (s14-cold-current-decode (car (s14-cold-original-prefix edges rom s nil)))))
      (marks (cadr (s14-cold-original-prefix edges rom s nil)))))
 :in-theory (union-theories '(s14-cold-current-cursor-ready s14-cold-current-decode) (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-every-actual-m1-scalar-operand-is-defined-before-its-fetch
 (let* ((out (s14-cold-original-prefix edges rom s nil)) (now (car out)) (marks (cadr out))
        (dec (s14-cold-current-decode now)) (arg (list bank)))
  (implies (and (natp start) (posp count) (<= (+ start count) 128)
      (equal (tp-get :plan s) (tp-plan start count)) (equal (nfix (tp-get :index s)) 0)
      (consp (tp-get :plan now)) (member-equal arg (cddar dec))
      (member-eq bank '(:token :ss :den :a :b :c :e :best :winner)))
    (s14-word-defined arg marks)))
 :hints (("Goal" :use ((:instance s14-every-actual-ordinary-original-m1-fetch-is-defined-before-it-reads (arg (list bank))))
 :in-theory (union-theories '(s14-outside-scratch tp-address tp-indices member-equal car-cons cdr-cons
   (:e member-equal) (:e tp-indices) (:e equal) (:e consp) (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not-induct t)))
