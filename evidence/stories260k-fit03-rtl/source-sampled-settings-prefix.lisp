(in-package "SV")
(include-book "source-settings-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; Keep a witness for the old physical seed word while the UART accumulates
; this packet. The upper and lower rails of an uncaptured byte may differ.
(defund s03-pending-seed-word-width-p (word)
  (and (4vec-p word)
       (unsigned-byte-p 128 (4vec->upper word))
       (unsigned-byte-p 128 (4vec->lower word))))

(defun-sk s03-pending-seed-carries-settings-bytes-p (bytes word)
  (exists old
    (and (s03-pending-seed-word-width-p old)
         (equal word (s03-seed-payload-capture bytes old)))))

(defthmd s03-an-empty-settings-payload-can-start-at-any-measured-width-seed-word
  (implies (s03-pending-seed-word-width-p word)
    (s03-pending-seed-carries-settings-bytes-p nil word))
  :hints (("Goal"
           :use ((:instance s03-pending-seed-carries-settings-bytes-p-suff (bytes nil) (old word)))
           :in-theory (e/d (s03-pending-seed-word-width-p s03-seed-payload-capture)
                           (s03-pending-seed-carries-settings-bytes-p)))))

(local (defthmd s03-one-pending-seed-byte-is-a-four-state-word
  (4vec-p (s03-seed-capture-byte byte word))
  :hints (("Goal" :in-theory (enable s03-seed-capture-byte)))))

(local (defthmd s03-the-settings-fold-of-a-prefix-and-one-more-byte-is-one-more-capture
  (implies (4vec-p old)
    (equal (s03-seed-payload-capture (append bytes (list byte)) old)
           (s03-seed-capture-byte byte (s03-seed-payload-capture bytes old))))
  :hints (("Goal"
           :induct (s03-seed-payload-capture bytes old)
           :in-theory (e/d (s03-one-pending-seed-byte-is-a-four-state-word)
                           (s03-seed-capture-byte 4vec-fix))))))

(defthmd s03-one-accepted-settings-byte-extends-the-saved-payload-relation
  (implies (s03-pending-seed-carries-settings-bytes-p bytes word)
    (s03-pending-seed-carries-settings-bytes-p
       (append bytes (list byte)) (s03-seed-capture-byte byte word)))
  :hints (("Goal"
           :use ((:instance s03-pending-seed-carries-settings-bytes-p-suff
                            (bytes (append bytes (list byte)))
                            (word (s03-seed-capture-byte byte word))
                            (old (s03-pending-seed-carries-settings-bytes-p-witness bytes word)))
                 (:instance s03-the-settings-fold-of-a-prefix-and-one-more-byte-is-one-more-capture
                            (old (s03-pending-seed-carries-settings-bytes-p-witness bytes word))))
           :expand ((s03-pending-seed-carries-settings-bytes-p bytes word))
           :in-theory (union-theories '(s03-pending-seed-word-width-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

; All sixteen byte positions replace the old word before the checksum edge.
(local (defthm s03-a-defined-settings-prefix-is-a-true-list
  (implies (s03-settings-byte-list-p bytes) (true-listp bytes))
  :rule-classes :forward-chaining))

(local (defthm s03-each-position-in-a-defined-settings-prefix-is-a-byte
  (implies (and (s03-settings-byte-list-p bytes) (natp index) (< index (len bytes)))
    (unsigned-byte-p 8 (nth index bytes)))
  :hints (("Goal" :induct (nth index bytes)
           :in-theory (e/d (s03-settings-byte-list-p nth len)
                           (unsigned-byte-p integer-range-p))))))

(local (defthmd s03-the-sixteen-settings-nth-values-are-the-first-sixteen-bytes
  (equal (list (nth 0 bytes) (nth 1 bytes) (nth 2 bytes) (nth 3 bytes)
               (nth 4 bytes) (nth 5 bytes) (nth 6 bytes) (nth 7 bytes)
               (nth 8 bytes) (nth 9 bytes) (nth 10 bytes) (nth 11 bytes)
               (nth 12 bytes) (nth 13 bytes) (nth 14 bytes) (nth 15 bytes))
         (take 16 bytes))
  :hints ((and (acl2::equal-by-nths-hint)
               (append (acl2::equal-by-nths-hint) '(:in-theory (disable nth))))
          ("Subgoal 1"
           :cases ((equal acl2::n 0) (equal acl2::n 1) (equal acl2::n 2) (equal acl2::n 3)
                   (equal acl2::n 4) (equal acl2::n 5) (equal acl2::n 6) (equal acl2::n 7)
                   (equal acl2::n 8) (equal acl2::n 9) (equal acl2::n 10) (equal acl2::n 11)
                   (equal acl2::n 12) (equal acl2::n 13) (equal acl2::n 14) (equal acl2::n 15))
           :in-theory (enable nth)))))

(local (defthm s03-eight-bit-ash-of-an-integer-is-multiplication-by-256
  (implies (integerp value)
    (equal (ash value 8) (* 256 value)))
  :hints (("Goal" :in-theory (enable ash floor)))))

(local (defthm s03-the-integer-little-endian-settings-fold-is-the-reference-seed
  (and (integerp (s03-seed-payload-little-endian bytes))
       (equal (s03-seed-payload-little-endian bytes) (acl2::ts-seed-bytes bytes)))
  :hints (("Goal" :induct (s03-seed-payload-little-endian bytes)
           :in-theory (enable s03-seed-payload-little-endian acl2::ts-seed-bytes)))))

(local (defthmd s03-a-nonempty-defined-settings-prefix-starts-with-an-eight-bit-byte
  (implies (and (s03-settings-byte-list-p bytes) (consp bytes))
    (unsigned-byte-p 8 (car bytes)))
  :hints (("Goal"
           :in-theory (e/d (s03-settings-byte-list-p)
                           (unsigned-byte-p integer-range-p))))))

(local (defthmd s03-a-full-capture-fold-replaces-both-rails-with-the-reference-seed
  (implies (and (s03-settings-byte-list-p bytes) (equal (len bytes) 16)
                (s03-pending-seed-word-width-p old))
    (equal (s03-seed-payload-capture bytes old) (acl2::ts-seed-bytes bytes)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-sixteen-settings-bytes-define-the-whole-seed
                            (upper (4vec->upper old)) (lower (4vec->lower old))
                            (b0 (nth 0 bytes)) (b1 (nth 1 bytes)) (b2 (nth 2 bytes)) (b3 (nth 3 bytes))
                            (b4 (nth 4 bytes)) (b5 (nth 5 bytes)) (b6 (nth 6 bytes)) (b7 (nth 7 bytes))
                            (b8 (nth 8 bytes)) (b9 (nth 9 bytes)) (b10 (nth 10 bytes)) (b11 (nth 11 bytes))
                            (b12 (nth 12 bytes)) (b13 (nth 13 bytes)) (b14 (nth 14 bytes)) (b15 (nth 15 bytes)))
                 (:instance 4vec-elim (x old))
                 s03-the-sixteen-settings-nth-values-are-the-first-sixteen-bytes)
           :in-theory (e/d (s03-pending-seed-word-width-p acl2::take-of-len-free
                            s03-a-nonempty-defined-settings-prefix-starts-with-an-eight-bit-byte)
                           (s03-settings-byte-list-p nth len s03-seed-payload-capture
                            s03-seed-payload-little-endian acl2::ts-seed-bytes
                            unsigned-byte-p integer-range-p 4vec-fix))))))

(defthm s03-sixteen-settings-bytes-determine-the-related-physical-pending-seed
  (implies (and (s03-pending-seed-carries-settings-bytes-p bytes word)
                (s03-settings-byte-list-p bytes) (equal (len bytes) 16))
    (equal word (acl2::ts-seed-bytes bytes)))
  :hints (("Goal"
           :use ((:instance s03-a-full-capture-fold-replaces-both-rails-with-the-reference-seed
                            (old (s03-pending-seed-carries-settings-bytes-p-witness bytes word))))
           :expand ((s03-pending-seed-carries-settings-bytes-p bytes word))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
