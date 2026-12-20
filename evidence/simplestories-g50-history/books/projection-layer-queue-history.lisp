(in-package "SV")

(include-book "projection-layer-queue-sample"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthm fq468-layer-q2-physical-cell-step
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-layer-q2-live-clock kind k envs outs)
                  (fq468-layer-q2-physical-ring-ok kind k outs)
                  (or (equal slot 0) (equal slot 1))
                  (fq468-layer-q2-defined-record kind (fq468-layer-q2-next-record kind slot k outs)))
             (equal (fq468-layer-q2-record kind slot (+ 2 k) outs)
                    (fq468-layer-q2-next-record kind slot k outs))))
  :hints (("Goal" :cases ((eq kind :request) (equal slot 0))
           :use (fq468-layer-q2-request-cell-0 fq468-layer-q2-request-cell-1
                 fq468-layer-q2-fault-cell-0 fq468-layer-q2-fault-cell-1
                 fq468-layer-q2-response-cell-0 fq468-layer-q2-response-cell-1)
           :in-theory (e/d (fq468-layer-q2-record fq468-layer-q2-incoming fq468-layer-q2-defined-record fq468-layer-q2-next-record)
                           (fq468-layer-q2-pin fq468-q2-slot fq468-layer-q2-live-clock fq468-layer-q2-physical-ring-ok
                            fsm-eval 4vec-part-select))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-layer-q2-only-occupied-cells-must-be-defined
  (let* ((push (fq468-q2-push count valid))
         (pop (fq468-q2-pop count ready))
         (pending (fq468-q2-view count rd first second))
         (next-count (+ (- count pop) push))
         (next-rd (fq468-q2-next-pointer rd pop))
         (expected-first (if (and (equal push 1) (equal wr 0)) incoming first))
         (expected-second (if (and (equal push 1) (equal wr 1)) incoming second))
         (next-pending (fq468-q2-view next-count next-rd next-first next-second)))
    (implies (and (fq468-q2-ring-ok count wr rd)
                  (unsigned-byte-p 1 valid) (unsigned-byte-p 1 ready)
                  (fq468-layer-q2-defined-queue kind pending)
                  (implies (equal push 1) (fq468-layer-q2-defined-record kind incoming))
                  (implies (fq468-layer-q2-defined-record kind expected-first) (equal next-first expected-first))
                  (implies (fq468-layer-q2-defined-record kind expected-second) (equal next-second expected-second)))
             (and (fq468-layer-q2-defined-queue kind next-pending)
                  (equal next-pending (fq468-q2-list-step pending push pop incoming))
                  (implies (equal pop 1)
                           (and (consp pending)
                                (fq468-layer-q2-defined-record kind (if (equal rd 0) first second)))))))
  :hints (("Goal" :cases ((equal count 0) (equal count 1) (equal rd 0)
                          (equal valid 1) (equal ready 1))
           :in-theory (e/d (fq468-q2-ring-ok fq468-q2-push fq468-q2-pop fq468-q2-next-pointer
                            fq468-q2-view fq468-q2-list-step unsigned-byte-p integer-range-p)
                           (fq468-layer-q2-defined-record))))
  :rule-classes nil))

(local (defthm fq468-layer-q2-a-pop-retires-the-oldest-pending-record
  (let* ((outs (fq468-outputs envs initst))
         (pending (fq468-layer-q2-pending kind k outs)))
    (implies (and (fq468-layer-q2-live-clock kind k envs outs)
                  (fq468-layer-q2-physical-ring-ok kind k outs)
                  (fq468-layer-q2-defined-queue kind pending)
                  (equal (fq468-layer-q2-pin kind 'pop-seen k outs) 1))
             (and (consp pending)
                  (equal (fq468-layer-q2-outgoing kind k outs) (car pending)))))
  :hints (("Goal"
           :cases ((equal (fq468-layer-q2-pin kind 'count-seen k (fq468-outputs envs initst)) 0)
                   (equal (fq468-layer-q2-pin kind 'count-seen k (fq468-outputs envs initst)) 1)
                   (equal (fq468-layer-q2-pin kind 'rd-seen k (fq468-outputs envs initst)) 0))
           :use (fq468-layer-q2-physical-control-step fq468-layer-q2-pop-provides-the-head)
           :in-theory (e/d (fq468-layer-q2-live-clock fq468-layer-q2-pending fq468-layer-q2-physical-ring-ok
                            fq468-q2-ring-ok fq468-q2-view fq468-q2-pop
                            unsigned-byte-p integer-range-p)
                           (fq468-outputs fq468-layer-q2-pin fq468-layer-q2-reset-samples
                            fq468-layer-q2-record fq468-layer-q2-defined-record fq468-layer-q2-incoming
                            fq468-layer-q2-outgoing fq468-clock fq468-layer-q2-constraints))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-layer-model-queues-follow-ordered-admission-and-retirement
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-layer-q2-live-clock kind k envs outs)
                  (fq468-layer-q2-physical-ring-ok kind k outs)
                  (fq468-layer-q2-defined-queue kind (fq468-layer-q2-pending kind k outs)))
             (and (fq468-layer-q2-physical-ring-ok kind (+ 2 k) outs)
                  (fq468-layer-q2-defined-queue kind (fq468-layer-q2-pending kind (+ 2 k) outs))
                  (implies (equal (fq468-layer-q2-pin kind 'pop-seen k outs) 1)
                           (and (consp (fq468-layer-q2-pending kind k outs))
                                (equal (fq468-layer-q2-outgoing kind k outs)
                                       (car (fq468-layer-q2-pending kind k outs)))))
                  (equal (fq468-layer-q2-pending kind (+ 2 k) outs)
                         (fq468-q2-list-step (fq468-layer-q2-pending kind k outs)
                                             (fq468-layer-q2-pin kind 'push-seen k outs)
                                             (fq468-layer-q2-pin kind 'pop-seen k outs)
                                             (fq468-layer-q2-incoming kind k outs))))))
  :hints (("Goal"
           :use (fq468-layer-q2-physical-control-step fq468-layer-q2-a-pop-retires-the-oldest-pending-record
                 (:instance fq468-layer-q2-physical-cell-step (slot 0))
                 (:instance fq468-layer-q2-physical-cell-step (slot 1))
                 (:instance fq468-q2-ring-step-preserves-ordered-pending-records
                   (count (fq468-layer-q2-pin kind 'count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-layer-q2-pin kind 'wr-seen k (fq468-outputs envs initst)))
                   (rd (fq468-layer-q2-pin kind 'rd-seen k (fq468-outputs envs initst)))
                   (valid (fq468-layer-q2-pin kind 'valid-seen k (fq468-outputs envs initst)))
                   (ready (fq468-layer-q2-pin kind 'ready-seen k (fq468-outputs envs initst)))
                   (incoming (fq468-layer-q2-incoming kind k (fq468-outputs envs initst)))
                   (first (fq468-layer-q2-record kind 0 k (fq468-outputs envs initst)))
                   (second (fq468-layer-q2-record kind 1 k (fq468-outputs envs initst))))
                 (:instance fq468-layer-q2-only-occupied-cells-must-be-defined
                   (count (fq468-layer-q2-pin kind 'count-seen k (fq468-outputs envs initst)))
                   (wr (fq468-layer-q2-pin kind 'wr-seen k (fq468-outputs envs initst)))
                   (rd (fq468-layer-q2-pin kind 'rd-seen k (fq468-outputs envs initst)))
                   (valid (fq468-layer-q2-pin kind 'valid-seen k (fq468-outputs envs initst)))
                   (ready (fq468-layer-q2-pin kind 'ready-seen k (fq468-outputs envs initst)))
                   (incoming (fq468-layer-q2-incoming kind k (fq468-outputs envs initst)))
                   (first (fq468-layer-q2-record kind 0 k (fq468-outputs envs initst)))
                   (second (fq468-layer-q2-record kind 1 k (fq468-outputs envs initst)))
                   (next-first (fq468-layer-q2-record kind 0 (+ 2 k) (fq468-outputs envs initst)))
                   (next-second (fq468-layer-q2-record kind 1 (+ 2 k) (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-layer-q2-physical-ring-ok fq468-layer-q2-live-clock fq468-layer-q2-pending
                            fq468-q2-view fq468-q2-pop fq468-layer-q2-next-record)
                           (fq468-q2-list-step fq468-layer-q2-record fq468-layer-q2-incoming fq468-layer-q2-outgoing
                            fq468-layer-q2-pin fq468-q2-ring-ok fq468-layer-q2-defined-record fq468-layer-q2-defined-queue unsigned-byte-p
                            fq468-clock fq468-layer-q2-constraints fq468-layer-q2-reset-samples))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-layer-q2-window (kind n k envs outs)
  (if (zp n)
      t
    (and (fq468-layer-q2-live-clock kind k envs outs)
         (fq468-layer-q2-window kind (1- n) (+ 2 k) envs outs))))

(defun fq468-layer-q2-accepted (kind outgoing n k outs)
  (if (zp n)
      nil
    (let* ((key (if outgoing 'pop-seen 'push-seen))
           (rest (fq468-layer-q2-accepted kind outgoing (1- n) (+ 2 k) outs)))
      (if (equal (fq468-layer-q2-pin kind key k outs) 1)
          (cons (if outgoing (fq468-layer-q2-outgoing kind k outs) (fq468-layer-q2-incoming kind k outs)) rest)
        rest))))

(local (defthm fq468-layer-q2-ordered-list-conservation
  (implies (or (not (equal pop 1)) (consp pending))
           (equal (append (if (equal pop 1) (list (car pending)) nil)
                          (fq468-q2-list-step pending push pop incoming))
                  (append pending (if (equal push 1) (list incoming) nil))))
  :hints (("Goal" :in-theory (enable fq468-q2-list-step)))))

(local (defthm fq468-layer-q2-conservation-extends-through-the-incoming-suffix
  (implies (equal (append retired next) (append pending admitted))
           (equal (append retired (append next suffix))
                  (append pending (append admitted suffix))))
  :hints (("Goal"
           :use ((:instance acl2::associativity-of-append (a retired) (b next) (c suffix))
                 (:instance acl2::associativity-of-append (a pending) (b admitted) (c suffix)))
           :in-theory (disable acl2::associativity-of-append)))
  :rule-classes nil))

(defthm fq468-g50-ordered-layer-model-queue-transfers-conserve-all-records
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-layer-q2-physical-ring-ok kind k outs)
                  (fq468-layer-q2-defined-queue kind (fq468-layer-q2-pending kind k outs))
                  (fq468-layer-q2-window kind n k envs outs))
             (and (fq468-layer-q2-physical-ring-ok kind end outs)
                  (fq468-layer-q2-defined-queue kind (fq468-layer-q2-pending kind end outs))
                  (equal (append (fq468-layer-q2-accepted kind t n k outs) (fq468-layer-q2-pending kind end outs))
                         (append (fq468-layer-q2-pending kind k outs) (fq468-layer-q2-accepted kind nil n k outs))))))
  :hints (("Goal" :induct (fq468-layer-q2-window kind n k envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-layer-q2-window fq468-layer-q2-accepted fq468-after-clocks acl2::associativity-of-append)
                           (fq468-layer-q2-pin fq468-layer-q2-pending fq468-q2-list-step fq468-layer-q2-live-clock
                            fq468-layer-q2-physical-ring-ok fq468-layer-q2-incoming fq468-layer-q2-outgoing fq468-layer-q2-defined-queue))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-layer-model-queues-follow-ordered-admission-and-retirement
                 (:instance fq468-layer-q2-ordered-list-conservation
                   (pending (fq468-layer-q2-pending kind k (fq468-outputs envs initst)))
                   (incoming (fq468-layer-q2-incoming kind k (fq468-outputs envs initst)))
                   (push (fq468-layer-q2-pin kind 'push-seen k (fq468-outputs envs initst)))
                   (pop (fq468-layer-q2-pin kind 'pop-seen k (fq468-outputs envs initst))))
                 (:instance fq468-layer-q2-conservation-extends-through-the-incoming-suffix
                   (retired (if (equal (fq468-layer-q2-pin kind 'pop-seen k (fq468-outputs envs initst)) 1)
                                (list (fq468-layer-q2-outgoing kind k (fq468-outputs envs initst))) nil))
                   (admitted (if (equal (fq468-layer-q2-pin kind 'push-seen k (fq468-outputs envs initst)) 1)
                                 (list (fq468-layer-q2-incoming kind k (fq468-outputs envs initst))) nil))
                   (pending (fq468-layer-q2-pending kind k (fq468-outputs envs initst)))
                   (next (fq468-layer-q2-pending kind (+ 2 k) (fq468-outputs envs initst)))
                   (suffix (fq468-layer-q2-accepted kind nil (1- n) (+ 2 k) (fq468-outputs envs initst)))))
           :do-not-induct t))
  :rule-classes nil)
