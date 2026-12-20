(in-package "SV")

(include-book "embedding-shell-ordinal-roundtrip" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-shell-response-origin" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defun fq468-q2-admission-offset (kind n k rank outs)
  (if (zp n)
      0
    (if (equal (fq468-q2-pin kind 'push-seen k outs) 1)
        (if (zp rank)
            0
          (+ 1 (fq468-q2-admission-offset kind (1- n) (+ 2 k) (1- rank) outs)))
      (+ 1 (fq468-q2-admission-offset kind (1- n) (+ 2 k) rank outs)))))

(defthm fq468-q2-selected-admission-offset-locates-the-original-clock
  (let ((a (fq468-q2-admission-offset kind n k rank outs)))
    (implies (and (natp n) (natp rank)
                  (< rank (len (fq468-q2-accepted kind nil n k outs))))
             (and (natp a) (< a n)
                  (equal (fq468-after-clocks a k)
                         (fq468-q2-admission-clock kind n k rank outs))
                  (equal (len (fq468-q2-accepted kind nil a k outs)) rank))))
  :hints (("Goal"
           :induct (fq468-q2-admission-offset kind n k rank outs)
           :in-theory (e/d (fq468-q2-admission-offset fq468-q2-admission-clock
                            fq468-q2-accepted fq468-after-clocks)
                           (fq468-q2-pin fq468-q2-incoming fq468-q2-outgoing))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-q2-window-splits-at-an-earlier-clock
  (implies (and (natp a) (natp extra)
                (fq468-q2-window kind (+ a 1 extra) k envs outs))
           (let ((edge (fq468-after-clocks a k)))
             (and (fq468-q2-window kind a k envs outs)
                  (fq468-q2-live-clock kind edge envs outs)
                  (fq468-q2-window kind extra (+ 2 edge) envs outs))))
  :hints (("Goal" :induct (fq468-after-clocks a k)
           :in-theory (e/d (fq468-q2-window fq468-after-clocks) (fq468-q2-live-clock))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil))

(local (defthm fq468-q2-window-qualifies-a-selected-admission-and-its-suffix
  (implies (and (natp a) (natp n) (< a n) (fq468-q2-window kind n k envs outs))
           (let ((edge (fq468-after-clocks a k)))
             (and (fq468-q2-window kind a k envs outs)
                  (fq468-q2-live-clock kind edge envs outs)
                  (fq468-q2-window kind (- (- n a) 1) (+ 2 edge) envs outs))))
  :hints (("Goal"
           :use ((:instance fq468-q2-window-splits-at-an-earlier-clock (extra (- (- n a) 1))))
           :in-theory (disable fq468-q2-window fq468-after-clocks fq468-q2-live-clock)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-q2-acceptance-count-splits-at-a-prefix
  (implies (and (natp a) (natp extra))
           (equal (len (fq468-q2-accepted kind outgoing (+ a extra) k outs))
                  (+ (len (fq468-q2-accepted kind outgoing a k outs))
                     (len (fq468-q2-accepted kind outgoing extra (fq468-after-clocks a k) outs)))))
  :hints (("Goal" :induct (fq468-q2-accepted kind outgoing a k outs)
           :in-theory (e/d (fq468-q2-accepted fq468-after-clocks)
                           (fq468-q2-pin fq468-q2-incoming fq468-q2-outgoing))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-q2-pop-count-decomposes-after-a-selected-edge
  (implies (posp n)
           (equal (len (fq468-q2-accepted kind t n k outs))
                  (+ (if (equal (fq468-q2-pin kind 'pop-seen k outs) 1) 1 0)
                     (len (fq468-q2-accepted kind t (1- n) (+ 2 k) outs)))))
  :hints (("Goal" :expand ((fq468-q2-accepted kind t n k outs))))
  :rule-classes nil))

(local (defthm fq468-q2-pop-count-after-an-earlier-clock
  (let* ((sample (fq468-after-clocks a k))
         (on-edge (if (equal (fq468-q2-pin kind 'pop-seen sample outs) 1) 1 0)))
    (implies (and (natp a) (natp n) (< a n))
             (equal (len (fq468-q2-accepted kind t (- (- n a) 1) (+ 2 sample) outs))
                    (- (len (fq468-q2-accepted kind t n k outs))
                       (+ (len (fq468-q2-accepted kind t a k outs)) on-edge)))))
  :hints (("Goal"
           :use ((:instance fq468-q2-acceptance-count-splits-at-a-prefix (outgoing t) (extra (- n a)))
                 (:instance fq468-q2-pop-count-decomposes-after-a-selected-edge
                   (n (- n a)) (k (fq468-after-clocks a k))))
           :in-theory (disable fq468-q2-accepted fq468-q2-pin fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-q2-counted-clock-offset-is-in-sample-units
  (implies (and (natp n) (natp k))
           (equal (fq468-after-clocks n k) (+ k (* 2 n))))
  :hints (("Goal" :induct (fq468-after-clocks n k)))
  :rule-classes nil))

(local (defthm fq468-q2-selected-admission-and-suffix-reach-the-same-pop
  (implies (and (natp a) (natp n) (< a n) (natp k))
           (equal (fq468-after-clocks (- (- n a) 1) (+ 2 (fq468-after-clocks a k)))
                  (fq468-after-clocks n k)))
  :hints (("Goal"
           :use (fq468-q2-counted-clock-offset-is-in-sample-units
                 (:instance fq468-q2-counted-clock-offset-is-in-sample-units (n a))
                 (:instance fq468-q2-counted-clock-offset-is-in-sample-units
                   (n (- (- n a) 1)) (k (+ 2 (fq468-after-clocks a k)))))
           :in-theory (disable fq468-after-clocks)
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-q2-empty-prefix-counts-the-pending-records
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-physical-ring-ok kind k outs)
                  (equal (fq468-q2-pending kind k outs) nil)
                  (fq468-q2-defined-queue kind nil)
                  (fq468-q2-window kind n k envs outs))
             (and (fq468-q2-physical-ring-ok kind end outs)
                  (fq468-q2-defined-queue kind (fq468-q2-pending kind end outs))
                  (equal (len (fq468-q2-pending kind end outs))
                         (- (len (fq468-q2-accepted kind nil n k outs))
                            (len (fq468-q2-accepted kind t n k outs)))))))
  :hints (("Goal"
           :use fq468-g50-ordered-shell-model-queue-transfers-conserve-all-records
           :in-theory (disable fq468-q2-physical-ring-ok fq468-q2-defined-queue fq468-q2-window
                               fq468-q2-pending fq468-q2-accepted fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-q2-terminal-pop-has-an-earlier-admission-ordinal
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (fq468-q2-physical-ring-ok kind k outs)
                  (equal (fq468-q2-pending kind k outs) nil)
                  (fq468-q2-defined-queue kind nil)
                  (fq468-q2-window kind n k envs outs)
                  (fq468-q2-live-clock kind end envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen end outs) 1))
             (< (len (fq468-q2-accepted kind t n k outs))
                (len (fq468-q2-accepted kind nil n k outs)))))
  :hints (("Goal"
           :use (fq468-q2-empty-prefix-counts-the-pending-records
                 (:instance fq468-g50-shell-model-queues-follow-ordered-admission-and-retirement
                   (k (fq468-after-clocks n k))))
           :in-theory (disable fq468-q2-physical-ring-ok fq468-q2-defined-queue fq468-q2-window fq468-q2-live-clock
                               fq468-q2-pending fq468-q2-pin fq468-q2-accepted fq468-after-clocks fq468-outputs)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-q2-pop-bit-counts-the-accepted-transfer
  (let* ((outs (fq468-outputs envs initst))
         (pop (fq468-q2-pin kind 'pop-seen k outs)))
    (implies (and (fq468-q2-live-clock kind k envs outs)
                  (fq468-q2-physical-ring-ok kind k outs))
             (equal pop (if (equal pop 1) 1 0))))
  :hints (("Goal" :use fq468-q2-physical-control-step
           :in-theory (e/d (fq468-q2-pop) (fq468-q2-pin fq468-q2-live-clock fq468-q2-physical-ring-ok fq468-outputs))))
  :rule-classes nil))

(defthm fq468-g50-shell-pop-selects-and-qualifies-the-admission-window
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (rank (len (fq468-q2-accepted kind t n k outs)))
         (admission (fq468-after-clocks a k))
         (clocks (- (- n a) 1)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (natp n) (natp k)
                  (equal a (fq468-q2-admission-offset kind n k rank outs))
                  (fq468-q2-physical-ring-ok kind k outs)
                  (equal (fq468-q2-pending kind k outs) nil)
                  (fq468-q2-defined-queue kind nil)
                  (fq468-q2-window kind n k envs outs)
                  (fq468-q2-live-clock kind end envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen end outs) 1))
             (and (natp a) (< a n)
                  (equal (fq468-q2-pin kind 'push-seen admission outs) 1)
                  (equal (fq468-after-clocks clocks (+ 2 admission)) end)
                  (equal (fq468-q2-outgoing kind end outs) (fq468-q2-incoming kind admission outs))
                  (fq468-shell-counted-retirement-window kind clocks admission envs outs))))
  :hints (("Goal"
           :use (fq468-q2-terminal-pop-has-an-earlier-admission-ordinal
                 fq468-g50-each-shell-retirement-selects-its-earlier-admission-ordinal
                 (:instance fq468-q2-selected-admission-offset-locates-the-original-clock
                   (rank (len (fq468-q2-accepted kind t n k (fq468-outputs envs initst)))) (outs (fq468-outputs envs initst)))
                 (:instance fq468-q2-window-qualifies-a-selected-admission-and-its-suffix (outs (fq468-outputs envs initst)))
                 (:instance fq468-q2-pop-count-after-an-earlier-clock (outs (fq468-outputs envs initst)))
                 (:instance fq468-q2-empty-prefix-counts-the-pending-records (n a))
                 (:instance fq468-q2-pop-bit-counts-the-accepted-transfer (k (fq468-after-clocks a k)))
                 fq468-q2-selected-admission-and-suffix-reach-the-same-pop)
           :in-theory (e/d (fq468-shell-counted-retirement-window)
                           (fq468-q2-physical-ring-ok fq468-q2-defined-queue fq468-q2-window fq468-q2-live-clock
                            fq468-q2-pending fq468-q2-incoming fq468-q2-outgoing fq468-q2-pin fq468-q2-admission-clock
                            fq468-q2-admission-offset fq468-q2-accepted fq468-after-clocks fq468-outputs))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-shell-pop-selects-its-admission-from-reset-release
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (end (fq468-after-clocks n start))
         (rank (len (fq468-q2-accepted kind t n start outs)))
         (admission (fq468-after-clocks a start))
         (clocks (- (- n a) 1)))
    (implies (and (or (eq kind :request) (eq kind :response))
                  (natp n)
                  (equal a (fq468-q2-admission-offset kind n start rank outs))
                  (fq468-q2-reset-release-clock kind k envs outs)
                  (fq468-q2-window kind n start envs outs)
                  (fq468-q2-live-clock kind end envs outs)
                  (equal (fq468-q2-pin kind 'pop-seen end outs) 1))
             (and (natp a) (< a n)
                  (equal (fq468-q2-pin kind 'push-seen admission outs) 1)
                  (equal (fq468-after-clocks clocks (+ 2 admission)) end)
                  (equal (fq468-q2-outgoing kind end outs) (fq468-q2-incoming kind admission outs))
                  (fq468-shell-counted-retirement-window kind clocks admission envs outs))))
  :hints (("Goal"
           :use (fq468-g50-shell-reset-release-anchors-a-new-empty-queue-history
                 (:instance fq468-g50-shell-pop-selects-and-qualifies-the-admission-window (k (+ 2 k))))
           :in-theory (disable fq468-q2-reset-release-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue
                               fq468-q2-window fq468-q2-live-clock fq468-q2-pending fq468-q2-incoming fq468-q2-outgoing
                               fq468-q2-pin fq468-q2-admission-offset fq468-q2-accepted fq468-after-clocks fq468-outputs
                               fq468-shell-counted-retirement-window)
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-embedding-response-selects-its-authenticated-retirement-from-reset-release
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (accept (fq468-after-clocks n start))
         (rank (len (fq468-q2-accepted :response t n start outs)))
         (retire (fq468-after-clocks a start))
         (clocks (- (- n a) 1)))
    (implies (and (natp n)
                  (equal a (fq468-q2-admission-offset :response n start rank outs))
                  (fq468-q2-reset-release-clock :response k envs outs)
                  (fq468-q2-window :response n start envs outs)
                  (fq468-q2-live-clock :response accept envs outs)
                  (fq468-embedding-reader-reply-clock accept envs outs)
                  (fq468-shell-response-origin-clock retire envs outs))
             (and (natp a) (< a n)
                  (fq468-shell-service-response-clock retire envs outs)
                  (equal (fq468-auth-queue-control-pin 'retire-seen retire outs) 1)
                  (not (logbitp (fq468-owner-pin 'read-seen retire outs) (fq468-owner-pin 'owners-seen retire outs)))
                  (fq468-shell-counted-retirement-window :response clocks retire envs outs)
                  (equal (fq468-after-clocks clocks (+ 2 retire)) accept)
                  (equal (fq468-embedding-memory-pin 'reader-rsp-valid accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'rsp-ready-seen accept outs) 1)
                  (equal (fq468-embedding-memory-pin 'reader-fault accept outs)
                         (fq468-model-service-pin 'response-fault retire outs))
                  (equal (fq468-embedding-memory-pin 'reader-data accept outs)
                         (fq468-model-service-pin 'response-data retire outs)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-shell-reset-release-anchors-a-new-empty-queue-history (kind :response))
                 (:instance fq468-g50-ordered-shell-model-queue-transfers-conserve-all-records
                   (kind :response) (k (+ 2 k)))
                 (:instance fq468-g50-accepted-embedding-response-pops-the-shell-fifo (k (fq468-after-clocks n (+ 2 k))))
                 (:instance fq468-g50-shell-pop-selects-its-admission-from-reset-release (kind :response))
                 (:instance fq468-g50-a-shell-response-push-comes-from-the-same-authenticated-retirement
                   (k (fq468-after-clocks a (+ 2 k)))))
           :in-theory (disable fq468-q2-reset-release-clock fq468-q2-physical-ring-ok fq468-q2-defined-queue
                               fq468-q2-window fq468-q2-live-clock fq468-q2-pending fq468-q2-incoming fq468-q2-outgoing
                               fq468-q2-pin fq468-q2-admission-offset fq468-q2-accepted fq468-after-clocks fq468-outputs
                               fq468-shell-counted-retirement-window fq468-auth-queue-control-pin fq468-shell-service-response-clock
                               fq468-shell-response-origin-clock fq468-embedding-reader-reply-clock
                               fq468-embedding-memory-pin fq468-model-service-pin fq468-owner-pin logbitp)
           :do-not-induct t))
  :rule-classes nil)
