(in-package "SV")

(include-book "embedding-arbiter-owner-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-owner-at-rank (rank k outs)
  (logbitp (fq468-owner-slot (fq468-owner-pin 'read-seen k outs) rank)
           (fq468-owner-pin 'owners-seen k outs)))

(defund fq468-owner-position-live (rank k outs)
  (and (fq468-g50-owner-ring-ok k outs)
       (unsigned-byte-p 4 rank)
       (< rank (fq468-owner-pin 'count-seen k outs))))

(defun fq468-owner-rank-after (n k rank outs)
  (if (zp n)
      rank
    (fq468-owner-rank-after (1- n) (+ 2 k) (- rank (fq468-owner-pin 'pop-seen k outs)) outs)))

(defun fq468-owner-survives (n k rank envs outs)
  (and (fq468-owner-position-live rank k outs)
       (or (zp n)
           (and (fq468-g50-owner-clock k envs outs)
                (<= (fq468-owner-pin 'pop-seen k outs) rank)
                (fq468-owner-survives (1- n) (+ 2 k) (- rank (fq468-owner-pin 'pop-seen k outs)) envs outs)))))

(local (defthm fq468-owner-of-a-retained-request-is-stable-on-a-clock
  (let* ((outs (fq468-outputs envs initst))
         (pop (fq468-owner-pin 'pop-seen k outs)))
    (implies (and (fq468-owner-position-live rank k outs)
                  (fq468-g50-owner-clock k envs outs) (<= pop rank))
             (equal (fq468-owner-at-rank (- rank pop) (+ 2 k) outs)
                    (fq468-owner-at-rank rank k outs))))
  :hints (("Goal"
           :use ((:instance fq468-g50-owner-ring-keeps-and-appends-in-request-order
                   (offset (- rank (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst))))))
           :in-theory (e/d (fq468-owner-at-rank fq468-owner-position-live fq468-g50-owner-clock fq468-owner-transfers-ok
                            unsigned-byte-p)
                           (fq468-outputs fq468-g50-owner-ring-ok fq468-clock fq468-owner-pin fq468-owner-slot logbitp))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-owner-is-retained-through-its-finite-response-window
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n k))
         (final-rank (fq468-owner-rank-after n k rank outs)))
    (implies (fq468-owner-survives n k rank envs outs)
             (and (fq468-owner-position-live final-rank end outs)
                  (equal (fq468-owner-at-rank final-rank end outs) (fq468-owner-at-rank rank k outs)))))
  :hints (("Goal"
           :induct (fq468-owner-survives n k rank envs (fq468-outputs envs initst))
           :in-theory (e/d (fq468-owner-survives fq468-owner-rank-after fq468-after-clocks)
                           (fq468-outputs fq468-owner-pin fq468-owner-position-live fq468-g50-owner-clock fq468-owner-at-rank))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2" :use fq468-owner-of-a-retained-request-is-stable-on-a-clock :do-not-induct t))
  :rule-classes nil))

(defund fq468-owner-request-reaches-response-head (n k envs outs)
  (let ((first (+ 2 k))
        (rank (- (fq468-owner-pin 'count-seen k outs) (fq468-owner-pin 'pop-seen k outs))))
    (and (fq468-g50-owner-ring-ok k outs)
         (fq468-g50-owner-clock k envs outs)
         (equal (fq468-owner-pin 'push-seen k outs) 1)
         (fq468-owner-survives n first rank envs outs)
         (equal (fq468-owner-rank-after n first rank outs) 0))))

(local (defthm fq468-live-owner-head-is-the-current-owner-bit
  (implies (fq468-owner-position-live 0 k outs)
           (and (< 0 (fq468-owner-pin 'count-seen k outs))
                (equal (fq468-owner-at-rank 0 k outs)
                       (logbitp (fq468-owner-pin 'read-seen k outs) (fq468-owner-pin 'owners-seen k outs)))))
  :hints (("Goal"
           :in-theory (e/d (fq468-owner-at-rank fq468-owner-position-live fq468-g50-owner-ring-ok
                            fq468-owner-ring-ok fq468-owner-slot acl2::loghead-identity)
                           (fq468-owner-pin unsigned-byte-p logbitp loghead))))
  :rule-classes nil))

(defthm fq468-g50-accepted-model-request-keeps-its-owner-at-the-response-head
  (let* ((outs (fq468-outputs envs initst))
         (end (fq468-after-clocks n (+ 2 k))))
    (implies (fq468-owner-request-reaches-response-head n k envs outs)
             (and (< 0 (fq468-owner-pin 'count-seen end outs))
                  (fq468-g50-owner-ring-ok end outs)
                  (equal (logbitp (fq468-owner-pin 'read-seen end outs) (fq468-owner-pin 'owners-seen end outs))
                         (equal (fq468-owner-pin 'layer-seen k outs) 1)))))
  :hints (("Goal"
           :use (fq468-g50-owner-ring-keeps-and-appends-in-request-order
                 (:instance fq468-owner-is-retained-through-its-finite-response-window
                   (k (+ 2 k))
                   (rank (- (fq468-owner-pin 'count-seen k (fq468-outputs envs initst))
                            (fq468-owner-pin 'pop-seen k (fq468-outputs envs initst)))))
                 (:instance fq468-live-owner-head-is-the-current-owner-bit
                   (k (fq468-after-clocks n (+ 2 k))) (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-owner-request-reaches-response-head fq468-owner-at-rank fq468-owner-position-live)
                           (fq468-outputs fq468-after-clocks fq468-g50-owner-ring-ok
                            fq468-g50-owner-clock fq468-owner-pin fq468-owner-slot logbitp
                            fq468-owner-survives fq468-owner-rank-after))
           :do-not-induct t))
  :rule-classes nil)
