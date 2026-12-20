(in-package "SV")

(include-book "embedding-queue-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "embedding-queue-rank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-q2-occupied-rank (kind rank k outs)
  (and (fq468-q2-physical-ring-ok kind k outs)
       (fq468-q2-defined-queue kind (fq468-q2-pending kind k outs))
       (natp rank) (< rank (len (fq468-q2-pending kind k outs)))))

(defun fq468-q2-rank-after (kind n k rank outs)
  (if (zp n)
      rank
    (fq468-q2-rank-after kind (1- n) (+ 2 k) (- rank (fq468-q2-pin kind 'pop-seen k outs)) outs)))

(defun fq468-q2-record-survives (kind n k rank envs outs)
  (if (zp n)
      t
    (and (fq468-q2-live-clock kind k envs outs)
         (<= (fq468-q2-pin kind 'pop-seen k outs) rank)
         (fq468-q2-record-survives kind (1- n) (+ 2 k) (- rank (fq468-q2-pin kind 'pop-seen k outs)) envs outs))))

(local (defthm fq468-q2-retained-record-keeps-its-rank-value-at-a-clock
  (let* ((outs (fq468-outputs envs initst))
         (pending (fq468-q2-pending kind k outs))
         (pop (fq468-q2-pin kind 'pop-seen k outs))
         (next-rank (- rank pop)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-occupied-rank kind rank k outs) (fq468-q2-live-clock kind k envs outs) (<= pop rank))
             (and (fq468-q2-occupied-rank kind next-rank (+ 2 k) outs)
                  (equal (nth next-rank (fq468-q2-pending kind (+ 2 k) outs)) (nth rank pending)))))
  :hints (("Goal"
           :use (fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement fq468-q2-physical-control-step
                 (:instance acl2::fq468-fifo-retained-record-keeps-its-adjusted-rank
                   (acl2::rank rank)
                   (acl2::pending (fq468-q2-pending kind k (fq468-outputs envs initst)))
                   (pop (fq468-q2-pin kind 'pop-seen k (fq468-outputs envs initst)))
                   (acl2::additions (if (equal (fq468-q2-pin kind 'push-seen k (fq468-outputs envs initst)) 1)
                                        (list (fq468-q2-incoming kind k (fq468-outputs envs initst))) nil))))
           :in-theory (e/d (fq468-q2-occupied-rank fq468-q2-pop fq468-q2-list-step)
                           (fq468-outputs fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue
                            fq468-q2-pending fq468-q2-incoming fq468-q2-pin nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-q2-newly-admitted-record-occupies-the-tail
  (let* ((outs (fq468-outputs envs initst))
         (pending (fq468-q2-pending kind k outs))
         (next-rank (- (len pending) (fq468-q2-pin kind 'pop-seen k outs))))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-physical-ring-ok kind k outs) (fq468-q2-defined-queue kind pending)
                  (fq468-q2-live-clock kind k envs outs) (equal (fq468-q2-pin kind 'push-seen k outs) 1))
             (and (fq468-q2-occupied-rank kind next-rank (+ 2 k) outs)
                  (equal (nth next-rank (fq468-q2-pending kind (+ 2 k) outs)) (fq468-q2-incoming kind k outs)))))
  :hints (("Goal"
           :use (fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement fq468-q2-physical-control-step
                 (:instance acl2::fq468-fifo-new-record-is-at-the-tail-after-retirement
                   (acl2::pending (fq468-q2-pending kind k (fq468-outputs envs initst)))
                   (pop (fq468-q2-pin kind 'pop-seen k (fq468-outputs envs initst)))
                   (acl2::incoming (fq468-q2-incoming kind k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-q2-occupied-rank fq468-q2-pop fq468-q2-list-step)
                           (fq468-outputs fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue
                            fq468-q2-pending fq468-q2-incoming fq468-q2-pin nth))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-q2-retained-record-stays-at-its-adjusted-rank-in-a-window
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (next-rank (fq468-q2-rank-after kind n k rank outs)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-occupied-rank kind rank k outs) (fq468-q2-record-survives kind n k rank envs outs))
             (and (fq468-q2-occupied-rank kind next-rank end outs)
                  (equal (nth next-rank (fq468-q2-pending kind end outs)) (nth rank (fq468-q2-pending kind k outs))))))
  :hints (("Goal"
           :induct (fq468-q2-record-survives kind n k rank envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-q2-record-survives fq468-after-clocks fq468-q2-rank-after)
                           (fq468-outputs fq468-q2-live-clock fq468-q2-occupied-rank fq468-q2-pending fq468-q2-pin nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-q2-retained-record-keeps-its-rank-value-at-a-clock :do-not-induct t))
  :rule-classes nil))

(defund fq468-q2-admitted-record-retires (kind n k envs outs)
  (let* ((first (+ 2 k))
         (end (fq468-after-clocks n first))
         (rank (- (len (fq468-q2-pending kind k outs)) (fq468-q2-pin kind 'pop-seen k outs))))
    (and (fq468-q2-physical-ring-ok kind k outs) (fq468-q2-defined-queue kind (fq468-q2-pending kind k outs))
         (fq468-q2-live-clock kind k envs outs) (equal (fq468-q2-pin kind 'push-seen k outs) 1)
         (fq468-q2-record-survives kind n first rank envs outs)
         (equal (fq468-q2-rank-after kind n first rank outs) 0)
         (fq468-q2-live-clock kind end envs outs) (equal (fq468-q2-pin kind 'pop-seen end outs) 1))))

(local (defthm fq468-q2-nth-at-head-is-car
  (equal (nth 0 x) (car x))
  :hints (("Goal" :in-theory (enable nth)))))

(defthm fq468-g50-shell-fifo-retirement-keeps-the-tracked-admitted-record
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k))))
    (implies (and (or (eq kind :request) (eq kind :response)) (fq468-q2-admitted-record-retires kind n k envs outs))
             (equal (fq468-q2-outgoing kind end outs) (fq468-q2-incoming kind k outs))))
  :hints (("Goal"
           :use (fq468-q2-newly-admitted-record-occupies-the-tail
                 (:instance fq468-q2-retained-record-stays-at-its-adjusted-rank-in-a-window
                   (k (+ 2 k))
                   (rank (- (len (fq468-q2-pending kind k (fq468-outputs envs initst)))
                            (fq468-q2-pin kind 'pop-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement
                   (k (fq468-after-clocks n (+ 2 k)))))
           :in-theory (e/d (fq468-q2-admitted-record-retires fq468-q2-occupied-rank)
                           (fq468-outputs fq468-after-clocks fq468-q2-rank-after fq468-q2-record-survives
                            fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue
                            fq468-q2-pending fq468-q2-incoming fq468-q2-outgoing fq468-q2-pin nth))
           :do-not-induct t))
  :rule-classes nil)
