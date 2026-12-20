(in-package "SV")

(include-book "embedding-queue-tracking" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; Find the physical low phase of an admission in the finite prefix.
(defun fq468-q2-admission-clock (kind n k rank outs)
  (if (zp n)
      k
    (if (equal (fq468-q2-pin kind 'push-seen k outs) 1)
        (if (zp rank)
            k
          (fq468-q2-admission-clock kind (1- n) (+ 2 k) (1- rank) outs))
      (fq468-q2-admission-clock kind (1- n) (+ 2 k) rank outs))))

(local (defthm fq468-q2-after-clocks-not-earlier
  (implies (natp k)
           (and (natp (fq468-after-clocks n k))
                (<= k (fq468-after-clocks n k))))
  :hints (("Goal" :induct (fq468-after-clocks n k)
           :in-theory (enable fq468-after-clocks)))
  :rule-classes ((:linear :corollary (implies (natp k) (<= k (fq468-after-clocks n k))))
                 (:type-prescription :corollary
                          (implies (natp k) (natp (fq468-after-clocks n k)))))))

(local (defthm fq468-q2-positive-nth-of-cons
  (implies (and (natp rank) (< 0 rank))
           (equal (nth rank (cons first rest)) (nth (1- rank) rest)))
  :hints (("Goal" :expand ((nth rank (cons first rest)))
           :do-not-induct t))))

(defthm fq468-q2-admission-ordinal-selects-its-actual-sampled-edge
  (let* ((record (fq468-q2-accepted kind nil n k outs))
         (admission (fq468-q2-admission-clock kind n k rank outs)))
    (implies (and (natp k) (natp rank) (< rank (len record)))
             (and (natp admission)
                  (<= k admission)
                  (< admission (fq468-after-clocks n k))
                  (equal (fq468-q2-pin kind 'push-seen admission outs) 1)
                  (equal (fq468-q2-incoming kind admission outs) (nth rank record)))))
  :hints (("Goal"
           :induct (fq468-q2-admission-clock kind n k rank outs)
           :in-theory (e/d (fq468-q2-admission-clock fq468-q2-accepted fq468-after-clocks)
                           (fq468-q2-pin fq468-q2-incoming fq468-q2-outgoing nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :expand ((fq468-q2-accepted kind nil n k outs)
                                   (fq468-after-clocks n k))))
  :rule-classes nil)

(local (defthm fq468-q2-appended-pending-head-is-next-retirement
  (implies (and (equal (append retired pending) admitted) (consp pending))
           (and (< (len retired) (len admitted))
                (equal (nth (len retired) admitted) (car pending))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (acl2::n (len retired))
                   (acl2::x retired) (acl2::y pending)))
           :in-theory (enable acl2::len-of-append len)
           :expand ((len pending))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-each-shell-retirement-selects-its-earlier-admission-ordinal
  (let* ((outs (fq468-outputs envs initst))
         (retire (fq468-after-clocks n k))
         (retirement-ordinal (len (fq468-q2-accepted kind t n k outs)))
         (admission (fq468-q2-admission-clock kind n k retirement-ordinal outs)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (natp k)
                  (fq468-q2-physical-ring-ok kind k outs)
                  (equal (fq468-q2-pending kind k outs) nil)
                  (fq468-q2-defined-queue kind nil)
                  (fq468-q2-window kind n k envs outs)
                  (fq468-q2-live-clock kind retire envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen retire outs) 1))
             (and (natp admission)
                  (<= k admission) (< admission retire)
                  (equal (fq468-q2-pin kind 'push-seen admission outs) 1)
                  (equal (fq468-q2-outgoing kind retire outs)
                         (fq468-q2-incoming kind admission outs)))))
  :hints (("Goal"
           :use (fq468-g50-ordered-shell-model-queue-transfers-conserve-all-records
                 (:instance fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement
                   (k (fq468-after-clocks n k)))
                 (:instance fq468-q2-admission-ordinal-selects-its-actual-sampled-edge
                   (rank (len (fq468-q2-accepted kind t n k (fq468-outputs envs initst))))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-q2-appended-pending-head-is-next-retirement
                   (retired (fq468-q2-accepted kind t n k (fq468-outputs envs initst)))
                   (pending (fq468-q2-pending kind (fq468-after-clocks n k) (fq468-outputs envs initst)))
                   (admitted (fq468-q2-accepted kind nil n k (fq468-outputs envs initst)))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-q2-admission-clock fq468-q2-accepted
                               fq468-q2-pending fq468-q2-physical-ring-ok fq468-q2-defined-queue
                               fq468-q2-window fq468-q2-live-clock fq468-q2-pin
                               fq468-q2-incoming fq468-q2-outgoing nth)
           :do-not-induct t))
  :rule-classes nil)

(local (defun fq468-q2-pop-rank-induction (kind n k rank outs)
  (if (zp n)
      rank
    (fq468-q2-pop-rank-induction kind (1- n) (+ 2 k)
                                (- rank (fq468-q2-pin kind 'pop-seen k outs)) outs))))

(local (defthm fq468-g50-live-shell-pop-is-binary
  (let* ((outs (fq468-outputs envs initst))
         (pop (fq468-q2-pin kind 'pop-seen k outs)))
    (implies (and (fq468-q2-live-clock kind k envs outs)
                  (fq468-q2-physical-ring-ok kind k outs))
             (or (equal pop 0) (equal pop 1))))
  :hints (("Goal" :use fq468-q2-physical-control-step
           :in-theory (enable fq468-q2-pop)))
  :rule-classes nil))

(local (defthm fq468-q2-pop-count-decomposes-at-the-first-clock
  (implies (not (zp n))
           (equal (len (fq468-q2-accepted kind t n k outs))
                  (+ (if (equal (fq468-q2-pin kind 'pop-seen k outs) 1) 1 0)
                     (len (fq468-q2-accepted kind t (1- n) (+ 2 k) outs)))))
  :hints (("Goal" :expand ((fq468-q2-accepted kind t n k outs))))
  :rule-classes nil))

(defthm fq468-g50-observed-pop-count-derives-the-surviving-shell-rank
  (let* ((outs (fq468-outputs envs initst))
         (pops (len (fq468-q2-accepted kind t n k outs))))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-physical-ring-ok kind k outs)
                  (fq468-q2-defined-queue kind (fq468-q2-pending kind k outs))
                  (fq468-q2-window kind n k envs outs)
                  (natp rank) (<= pops rank))
             (and (fq468-q2-record-survives kind n k rank envs outs)
                  (equal (fq468-q2-rank-after kind n k rank outs) (- rank pops)))))
  :hints (("Goal"
           :induct (fq468-q2-pop-rank-induction kind n k rank (fq468-outputs envs initst))
           :in-theory (e/d (fq468-q2-window fq468-q2-accepted fq468-q2-record-survives fq468-q2-rank-after)
                           (fq468-outputs fq468-q2-pin fq468-q2-live-clock fq468-q2-physical-ring-ok
                            fq468-q2-defined-queue fq468-q2-pending))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement fq468-g50-live-shell-pop-is-binary
                 (:instance fq468-q2-pop-count-decomposes-at-the-first-clock (outs (fq468-outputs envs initst))))
           :expand ((fq468-q2-accepted kind t n k (fq468-outputs envs initst))
                    (fq468-q2-window kind n k envs (fq468-outputs envs initst))
                    (fq468-q2-record-survives kind n k rank envs (fq468-outputs envs initst))
                    (fq468-q2-rank-after kind n k rank (fq468-outputs envs initst)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-pop-count-and-live-head-identify-a-tracked-shell-retirement
  (let* ((outs (fq468-outputs envs initst))
         (first (+ 2 k))
         (retire (fq468-after-clocks n first))
         (rank (- (len (fq468-q2-pending kind k outs))
                  (fq468-q2-pin kind 'pop-seen k outs))))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-physical-ring-ok kind k outs)
                  (fq468-q2-defined-queue kind (fq468-q2-pending kind k outs))
                  (fq468-q2-live-clock kind k envs outs)
                  (equal (fq468-q2-pin kind 'push-seen k outs) 1)
                  (fq468-q2-window kind n first envs outs)
                  (equal (len (fq468-q2-accepted kind t n first outs)) rank)
                  (fq468-q2-live-clock kind retire envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen retire outs) 1))
             (fq468-q2-admitted-record-retires kind n k envs outs)))
  :hints (("Goal"
           :use (fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement
                 (:instance fq468-g50-observed-pop-count-derives-the-surviving-shell-rank
                   (k (+ 2 k))
                   (rank (- (len (fq468-q2-pending kind k (fq468-outputs envs initst)))
                            (fq468-q2-pin kind 'pop-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-q2-admitted-record-retires)
                           (fq468-outputs fq468-after-clocks fq468-q2-accepted fq468-q2-window
                            fq468-q2-record-survives fq468-q2-rank-after fq468-q2-pending
                            fq468-q2-physical-ring-ok fq468-q2-defined-queue fq468-q2-live-clock fq468-q2-pin))
           :do-not-induct t))
  :rule-classes nil)

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (make-event
  '(def-svtv-generalized-thm fq468-req-queue-releases-reset-empty-algebra
     :svtv fq468-req-queue-edge :svtv-spec fq468-req-queue-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 1))
     :unsigned-byte-hyps t :output-vars (next-count next-wr next-rd)
     :concl (and (equal next-count 0) (equal next-wr 0) (equal next-rd 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-request-queue-is-empty-at-reset-release
    :svtv-spec-thmname fq468-req-queue-releases-reset-empty-algebra
    :eliminate-override-vars :all :rule-classes nil))
 (make-event
  '(def-svtv-generalized-thm fq468-rsp-queue-releases-reset-empty-algebra
     :svtv fq468-rsp-queue-edge :svtv-spec fq468-rsp-queue-spec
     :input-vars () :spec-override-vars () :override-vars ()
     :override-var-bindings ((reset 0) (rise-reset 0) (after-reset 1))
     :unsigned-byte-hyps t :output-vars (next-count next-wr next-rd)
     :concl (and (equal next-count 0) (equal next-wr 0) (equal next-rd 0))))
 (make-event
  '(def-svtv-to-fsm-thm fq468-g50-response-queue-is-empty-at-reset-release
    :svtv-spec-thmname fq468-rsp-queue-releases-reset-empty-algebra
    :eliminate-override-vars :all :rule-classes nil)))

(defund fq468-q2-reset-release-clock (kind k envs outs)
  (and (fq468-clock (fq468-q2-constraints kind) k envs outs)
       (equal (fq468-q2-pin kind 'reset-seen k outs) 0)
       (equal (fq468-q2-pin kind 'rise-reset-seen (+ 1 k) outs) 0)
       (equal (fq468-q2-pin kind 'after-reset-seen (+ 2 k) outs) 1)))

(local (defthm fq468-q2-release-sample-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-shell-reset-release-anchors-a-new-empty-queue-history
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-reset-release-clock kind k envs outs))
             (and (natp start)
                  (fq468-q2-physical-ring-ok kind start outs)
                  (equal (fq468-q2-pending kind start outs) nil)
                  (fq468-q2-defined-queue kind nil))))
  :hints (("Goal" :cases ((eq kind :request))
           :use (fq468-q2-release-sample-indices
                 (:instance fq468-g50-request-queue-is-empty-at-reset-release
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-g50-response-queue-is-empty-at-reset-release
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (fq468-q2-edge-theory fq468-q2-reset-release-clock fq468-q2-physical-ring-ok
                                           fq468-q2-ring-ok fq468-q2-pending fq468-q2-view fq468-q2-defined-queue)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-shell-retirement-matches-the-admission-since-reset-release
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (retire (fq468-after-clocks n start))
         (rank (len (fq468-q2-accepted kind t n start outs)))
         (admission (fq468-q2-admission-clock kind n start rank outs)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-reset-release-clock kind k envs outs)
                  (fq468-q2-window kind n start envs outs)
                  (fq468-q2-live-clock kind retire envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen retire outs) 1))
             (and (<= start admission) (< admission retire)
                  (equal (fq468-q2-pin kind 'push-seen admission outs) 1)
                  (equal (fq468-q2-outgoing kind retire outs)
                         (fq468-q2-incoming kind admission outs)))))
  :hints (("Goal"
           :use (fq468-g50-shell-reset-release-anchors-a-new-empty-queue-history
                 (:instance fq468-g50-each-shell-retirement-selects-its-earlier-admission-ordinal (k (+ 2 k))))
           :in-theory (disable fq468-outputs fq468-after-clocks fq468-q2-admission-clock fq468-q2-accepted
                               fq468-q2-reset-release-clock fq468-q2-window fq468-q2-live-clock
                               fq468-q2-pin fq468-q2-incoming fq468-q2-outgoing)
           :do-not-induct t))
  :rule-classes nil)
