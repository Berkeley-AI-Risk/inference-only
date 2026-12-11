(in-package "SV")
(include-book "source-settings-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-pending-seed-is-a-checked-physical-saved-contact
  (s03-contact-saved-state-check-p '("pending_seed"))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register
  (b* (((mv next pre post) (s03-source-edge (s03-source-edge-environment prior pins common))))
    (and (equal (car (s03-measured-paths '("pending_seed") pre)) (s03-pending-settings-word prior))
         (equal (car (s03-measured-paths '("pending_seed") post)) (s03-pending-settings-word next))))
  :hints (("Goal"
           :use (s03-pending-seed-is-a-checked-physical-saved-contact
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state (paths '("pending_seed")))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("pending_seed")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-pending-settings-word (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory)))))

(defund s03-settings-byte-captured-on-edge (inputs)
  (b* (((list rst valid sending index opcode byte &) inputs))
    (if (s03-settings-captures-byte-p rst valid sending index opcode) (list byte) nil)))

(local (defthmd s03-one-settings-cut-is-a-single-byte-capture-or-a-hold
  (let ((old (car (s03-measured-paths '("pending_seed") pre)))
        (inputs (s03-measured-paths *s03-settings-contact-paths* pre)))
    (equal (s03-settings-capture-step inputs)
           (s03-seed-payload-capture (s03-settings-byte-captured-on-edge inputs) old)))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-settings-capture-step
                              s03-settings-byte-captured-on-edge s03-seed-payload-capture)))))

(defun s03-observed-settings-captures (pins prior common)
  (if (endp pins) (mv nil t prior)
    (b* (((mv next pre &) (s03-source-edge (s03-source-edge-environment prior (car pins) common)))
         (inputs (s03-measured-paths *s03-settings-contact-paths* pre))
         ((mv remaining defined final) (s03-observed-settings-captures (cdr pins) next common)))
      (mv (append (s03-settings-byte-captured-on-edge inputs) remaining)
          (and (s03-settings-cut-defined-p inputs) defined) final))))

(local (defthmd s03-the-pending-settings-word-is-four-state
  (4vec-p (s03-pending-settings-word prior))
  :hints (("Goal" :in-theory (enable s03-pending-settings-word svexlist-eval)))))

(local (defthmd s03-capturing-one-settings-byte-produces-a-four-state-word
  (4vec-p (s03-seed-capture-byte byte old))
  :hints (("Goal" :in-theory (enable s03-seed-capture-byte)))))

(local (defthmd s03-settings-fold-over-two-consecutive-byte-lists
  (implies (4vec-p old)
    (equal (s03-seed-payload-capture (append a b) old)
           (s03-seed-payload-capture b (s03-seed-payload-capture a old))))
  :hints (("Goal" :induct (s03-seed-payload-capture a old)
           :in-theory (e/d (s03-capturing-one-settings-byte-produces-a-four-state-word)
                            (s03-seed-capture-byte 4vec-fix))))))


(defthm stories260k-fit03-the-physical-settings-payload-register-contains-the-fold-of-its-measured-captures
  (mv-let (bytes defined final) (s03-observed-settings-captures pins prior common)
    (implies defined
      (equal (s03-pending-settings-word final)
             (s03-seed-payload-capture bytes (s03-pending-settings-word prior)))))
  :hints (("Goal" :induct (s03-observed-settings-captures pins prior common)
           :in-theory (e/d (s03-settings-fold-over-two-consecutive-byte-lists
                            s03-the-pending-settings-word-is-four-state)
                           (s03-settings-byte-captured-on-edge s03-settings-cut-defined-p
                            s03-source-edge s03-source-edge-environment s03-pending-settings-word
                            s03-settings-capture-step s03-measured-paths)))
          ("Subgoal *1/2"
           :use ((:instance s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register (pins (car pins)))
                 (:instance stories260k-fit03-the-measured-settings-transition-captures-the-observed-byte-or-preserves-the-pending-seed
                            (env (s03-source-edge-environment prior (car pins) common)))
                 (:instance s03-one-settings-cut-is-a-single-byte-capture-or-a-hold
                            (pre (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior (car pins) common))))))))
  :rule-classes nil)

(defun s03-settings-byte-list-p (bytes)
  (if (atom bytes) (null bytes)
    (and (unsigned-byte-p 8 (car bytes)) (s03-settings-byte-list-p (cdr bytes)))))

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

(local (defthmd s03-canonical-pending-seed-prefix-is-an-integer
  (integerp (s03-seed-payload-little-endian bytes))
  :hints (("Goal" :induct (s03-seed-payload-little-endian bytes)
           :in-theory (enable s03-seed-payload-little-endian)))))

(local (defthm s03-ash-eight-on-an-integer-word
  (implies (integerp word)
    (equal (ash word 8) (* 256 word)))
  :hints (("Goal" :in-theory (enable ash floor)))))

(local (defthmd s03-payload-little-endian-fold-agrees-with-the-sampled-service-reference
  (equal (s03-seed-payload-little-endian bytes) (acl2::ts-seed-bytes bytes))
  :hints (("Goal" :induct (s03-seed-payload-little-endian bytes)
           :in-theory (enable s03-seed-payload-little-endian acl2::ts-seed-bytes s03-canonical-pending-seed-prefix-is-an-integer)))))

(local (defthm s03-a-defined-settings-payload-is-a-proper-list
  (implies (s03-settings-byte-list-p bytes) (true-listp bytes))
  :rule-classes :forward-chaining))

(local (defthm s03-each-byte-of-a-defined-settings-payload-has-eight-bits
  (implies (and (s03-settings-byte-list-p bytes)
                (natp n) (< n (len bytes)))
    (unsigned-byte-p 8 (nth n bytes)))
  :hints (("Goal" :induct (nth n bytes)
           :in-theory (e/d (s03-settings-byte-list-p nth len)
                           (unsigned-byte-p integer-range-p))))))

(local (defthm s03-rebuilding-the-settings-list-preserves-each-of-the-sixteen-indices
  (implies (and (natp index) (< index 16))
    (equal (nth index (list (car bytes) (nth 1 bytes) (nth 2 bytes) (nth 3 bytes)
                     (nth 4 bytes) (nth 5 bytes) (nth 6 bytes) (nth 7 bytes)
                     (nth 8 bytes) (nth 9 bytes) (nth 10 bytes) (nth 11 bytes)
                     (nth 12 bytes) (nth 13 bytes) (nth 14 bytes) (nth 15 bytes)))
           (nth index bytes)))
  :hints (("Goal"
           :cases ((equal index 0) (equal index 1) (equal index 2) (equal index 3)
                   (equal index 4) (equal index 5) (equal index 6) (equal index 7)
                   (equal index 8) (equal index 9) (equal index 10) (equal index 11)
                   (equal index 12) (equal index 13) (equal index 14) (equal index 15))
           :in-theory (enable nth)))))

(local (defthmd s03-the-sixteen-nth-terms-are-the-first-sixteen-bytes
  (equal (list (car bytes) (nth 1 bytes) (nth 2 bytes) (nth 3 bytes)
               (nth 4 bytes) (nth 5 bytes) (nth 6 bytes) (nth 7 bytes)
               (nth 8 bytes) (nth 9 bytes) (nth 10 bytes) (nth 11 bytes)
               (nth 12 bytes) (nth 13 bytes) (nth 14 bytes) (nth 15 bytes))
         (take 16 bytes))
  :hints ((and (acl2::equal-by-nths-hint)
               (append (acl2::equal-by-nths-hint) '(:in-theory (disable nth))))
          ("Subgoal 1"
           :use ((:instance s03-rebuilding-the-settings-list-preserves-each-of-the-sixteen-indices
                            (index acl2::n)))))))

(local (defthmd s03-a-sixteen-byte-list-is-its-exact-sixteen-measured-bytes
  (implies (and (true-listp bytes) (equal (len bytes) 16))
    (equal (list (nth 0 bytes) (nth 1 bytes) (nth 2 bytes) (nth 3 bytes)
                 (nth 4 bytes) (nth 5 bytes) (nth 6 bytes) (nth 7 bytes)
                 (nth 8 bytes) (nth 9 bytes) (nth 10 bytes) (nth 11 bytes)
                 (nth 12 bytes) (nth 13 bytes) (nth 14 bytes) (nth 15 bytes))
           bytes))
  :hints (("Goal" :use (s03-the-sixteen-nth-terms-are-the-first-sixteen-bytes
                         (:instance acl2::take-of-len-free (acl2::len 16) (acl2::x bytes)))
           :in-theory (disable nth s03-the-sixteen-nth-terms-are-the-first-sixteen-bytes
                                acl2::take-of-len-free)))))

(local (defthm s03-the-first-byte-of-the-defined-nonempty-payload-has-eight-bits
  (implies (and (s03-settings-byte-list-p bytes) (consp bytes))
    (unsigned-byte-p 8 (car bytes)))
  :hints (("Goal" :in-theory (e/d (s03-settings-byte-list-p)
                                  (unsigned-byte-p integer-range-p))))))

(local (defthmd s03-sixteen-defined-measured-captures-fill-the-reference-seed
  (implies (and (s03-settings-byte-list-p bytes) (equal (len bytes) 16)
                (4vec-p old) (unsigned-byte-p 128 (4vec->upper old)) (unsigned-byte-p 128 (4vec->lower old)))
    (equal (s03-seed-payload-capture bytes old) (acl2::ts-seed-bytes bytes)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-sixteen-settings-bytes-define-the-whole-seed
                            (upper (4vec->upper old)) (lower (4vec->lower old))
                            (b0 (nth 0 bytes)) (b1 (nth 1 bytes)) (b2 (nth 2 bytes))
                            (b3 (nth 3 bytes)) (b4 (nth 4 bytes)) (b5 (nth 5 bytes))
                            (b6 (nth 6 bytes)) (b7 (nth 7 bytes)) (b8 (nth 8 bytes))
                            (b9 (nth 9 bytes)) (b10 (nth 10 bytes)) (b11 (nth 11 bytes))
                            (b12 (nth 12 bytes)) (b13 (nth 13 bytes)) (b14 (nth 14 bytes))
                            (b15 (nth 15 bytes)))
                 (:instance 4vec-elim (x old))
                 s03-a-sixteen-byte-list-is-its-exact-sixteen-measured-bytes)
           :in-theory (e/d (s03-payload-little-endian-fold-agrees-with-the-sampled-service-reference
                            s03-each-byte-of-a-defined-settings-payload-has-eight-bits
                            s03-the-first-byte-of-the-defined-nonempty-payload-has-eight-bits)
                            (s03-settings-byte-list-p nth len s03-seed-payload-capture acl2::ts-seed-bytes s03-seed-payload-little-endian
                             unsigned-byte-p integer-range-p 4vec-fix))))))

(defthm stories260k-fit03-sixteen-observed-physical-settings-captures-produce-the-reference-request-seed
  (b* (((mv bytes defined final) (s03-observed-settings-captures pins prior common))
       (old (s03-pending-settings-word prior)))
    (implies (and defined (s03-settings-byte-list-p bytes) (equal (len bytes) 16)
                  (unsigned-byte-p 128 (4vec->upper old)) (unsigned-byte-p 128 (4vec->lower old)))
      (equal (s03-pending-settings-word final) (acl2::ts-seed-bytes bytes))))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-settings-payload-register-contains-the-fold-of-its-measured-captures
                 s03-the-pending-settings-word-is-four-state
                 (:instance s03-sixteen-defined-measured-captures-fill-the-reference-seed
                            (bytes (mv-nth 0 (s03-observed-settings-captures pins prior common)))
                            (old (s03-pending-settings-word prior))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
