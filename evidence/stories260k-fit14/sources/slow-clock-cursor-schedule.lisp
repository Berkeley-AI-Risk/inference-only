(in-package "ACL2")
(include-book "slow-clock-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-transition" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable m5d-source-block m5d-body-width m5d-within-block m5d-first-pc
                   m5d-next-block-site m5d-pc-dim tp-count tp-layer tp-slot (tau-system))))

(defund m5d-clock-source-op (pc ell pos)
  (car (nth (m5d-within-block pc) (cadr (m5d-source-block pc ell pos)))))

(defund m5d-slow-engine-selected (engine cursor)
  (and (equal (nth 0 cursor) 1)
       (equal (m5d-clock-source-op (nth 2 cursor) (nth 7 cursor) (nth 8 cursor)) engine)))

(defund m5d-slow-model-cursor-status (engine cursor words)
  (let ((digits (if (equal engine :isqrt) 23 64)))
    (and (unsigned-byte-p (if (equal engine :isqrt) 5 6) (nth 2 words))
         (m5d-slow-age-status digits (m5d-slow-engine-selected engine cursor) (nth 3 cursor)
                             (nth 0 words) (nth 1 words) (nth 2 words)))))

(local
 (defthmd m5d-selected-iterative-instruction-lasts-128-clocks
  (implies (member-eq (m5d-clock-source-op pc ell pos) '(:isqrt :div))
           (equal (m5d-pc-slot pc ell pos) 128))
  :hints (("Goal" :in-theory (enable m5d-clock-source-op m5d-pc-slot tp-slot)))))

(defthmd m5d-slow-clock-aged-status-follows-literally-the-next-source-cursor
  (let* ((old (list 1 0 pc age i j k ell pos limit))
         (target (m5d-pc-target pc age i j k ell pos limit))
         (rootp (equal engine :isqrt))
         (active (m5d-slow-engine-selected engine old))
         (busy (nth 0 words)) (valid (nth 1 words)) (count (nth 2 words))
         (new (m5d-slow-age-clock (if rootp 22 63) busy valid count
                                 (and active (equal age 2))
                                 (and active (equal age 127)))))
   (implies (and (member-eq engine '(:isqrt :div))
                 (m5d-live-coordinate-p pc age i j k ell pos limit)
                 (m5d-slow-model-cursor-status engine old words))
      (m5d-slow-model-cursor-status engine target new)))
  :hints (("Goal"
    :use (m5d-selected-iterative-instruction-lasts-128-clocks)
    :in-theory (e/d (m5d-slow-model-cursor-status m5d-slow-engine-selected m5d-pc-target
               m5d-pc-class m5d-live-coordinate-p m5d-slow-age-status m5d-slow-age-clock
               unsigned-byte-p integer-range-p)
              (m5d-pc-slot m5d-hardware-coordinate-p m5d-clock-source-op))
    :do-not-induct t)))

(defthmd m5d-slow-status-is-idle-on-any-entry-cursor
 (implies (or (not (equal (nth 0 cursor) 1)) (equal (nth 3 cursor) 0))
   (m5d-slow-model-cursor-status engine cursor '(0 0 0)))
 :hints (("Goal" :in-theory (enable m5d-slow-model-cursor-status m5d-slow-engine-selected
                                   m5d-slow-age-status))))
