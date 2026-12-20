(in-package "SV")

(include-book "embedding-packed-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-width-pair" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthm fq468-pack-five-low-words
  (implies (qpw-wordsp xs)
           (equal (loghead 1280 (acl2::ssv-pack-words xs))
                  (logapp 256 (nfix (nth 0 xs))
                   (logapp 256 (nfix (nth 1 xs))
                    (logapp 256 (nfix (nth 2 xs))
                     (logapp 256 (nfix (nth 3 xs)) (nfix (nth 4 xs))))))))
  :hints (("Goal"
           :in-theory (enable qpw-pack-is-the-original-word-concatenation
                              qpw-wordsp bitops::loghead-of-logapp-split)
           :do-not-induct t))))

(local (defthm fq468-pack-five-addressed-words
  (implies (and (natp pair) (qpw-wordsp words))
           (let ((offset (* 5 pair)))
             (equal (loghead 1280 (logtail (* 1280 pair) (acl2::ssv-pack-words words)))
                    (logapp 256 (nfix (nth offset words))
                     (logapp 256 (nfix (nth (+ 1 offset) words))
                      (logapp 256 (nfix (nth (+ 2 offset) words))
                       (logapp 256 (nfix (nth (+ 3 offset) words))
                                   (nfix (nth (+ 4 offset) words)))))))))
  :hints (("Goal"
           :use ((:instance qpw-tail-of-packed-words (n (* 5 pair)) (xs words))
                 (:instance fq468-pack-five-low-words (xs (nthcdr (* 5 pair) words))))
           :in-theory (e/d (acl2::nth-of-nthcdr)
                           (qpw-tail-of-packed-words fq468-pack-five-low-words
                            acl2::ssv-pack-words nthcdr nth loghead logtail logapp))))))

(local (defthm fq468-five-word-stripe-slices
  (implies (and (natp pair) (qpw-wordsp words))
           (let* ((packed (acl2::ssv-pack-words words))
                  (start (* 1280 pair))
                  (window (loghead 1280 (logtail start packed))))
             (and (equal (acl2::ssv-stripe packed (* 2 pair)) (loghead 640 window))
                  (equal (acl2::ssv-stripe packed (+ 1 (* 2 pair))) (logtail 640 window)))))
  :hints (("Goal"
           :in-theory (enable acl2::ssv-stripe bitops::logtail-of-loghead
                              bitops::logtail-of-logtail)))))

(local (defthm fq468-nth-model-word-width
  (implies (and (natp n) (qpw-wordsp words))
           (unsigned-byte-p 256 (nfix (nth n words))))
  :hints (("Goal"
           :use ((:instance qpw-indexed-word (xs words))
                 (:instance bitops::unsigned-byte-p-of-loghead
                   (size 256) (size1 256) (i (logtail (* 256 n) (acl2::ssv-pack-words words)))))
           :in-theory (union-theories (theory 'minimal-theory) '((:e nfix) (:e <) (:e integerp)))
           :do-not-induct t))))

(defthm fq468-five-model-words-supply-the-two-reference-stripes
  (implies (and (natp pair) (qpw-wordsp words))
           (let* ((offset (* 5 pair))
                  (w0 (nfix (nth offset words)))
                  (w1 (nfix (nth (+ 1 offset) words)))
                  (w2 (nfix (nth (+ 2 offset) words)))
                  (w3 (nfix (nth (+ 3 offset) words)))
                  (w4 (nfix (nth (+ 4 offset) words)))
                  (packed (acl2::ssv-pack-words words)))
             (and (equal (acl2::ssv-stripe packed (* 2 pair))
                         (logapp 256 w0 (logapp 256 w1 (loghead 128 w2))))
                  (equal (acl2::ssv-stripe packed (+ 1 (* 2 pair)))
                         (logapp 128 (logtail 128 w2) (logapp 256 w3 w4))))))
  :hints (("Goal"
           :use (fq468-pack-five-addressed-words fq468-five-word-stripe-slices
                 (:instance acl2::fq468-width-adapter-pair-splits-five-packed-words-at-bit-640
                   (w0 (nfix (nth (* 5 pair) words)))
                   (w1 (nfix (nth (+ 1 (* 5 pair)) words)))
                   (w2 (nfix (nth (+ 2 (* 5 pair)) words)))
                   (w3 (nfix (nth (+ 3 (* 5 pair)) words)))
                   (w4 (nfix (nth (+ 4 (* 5 pair)) words)))))
           :in-theory (disable fq468-pack-five-addressed-words fq468-five-word-stripe-slices qpw-nth-natural
                               acl2::ssv-stripe acl2::ssv-pack-words loghead logtail logapp nth)
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-wordsp-take-within-length
  (implies (and (natp n) (<= n (len words)) (qpw-wordsp words))
           (qpw-wordsp (take n words)))
  :hints (("Goal" :induct (qpw-tail-induct n words)
           :in-theory (enable qpw-tail-induct qpw-wordsp take)))))

(defthm fq468-five-addressed-embedding-image-words-supply-the-reference-stripes
  (let* ((base (+ 171480 (* 640 group)))
         (addr (+ base (* 5 pair)))
         (w0 (nfix (nth addr image)))
         (w1 (nfix (nth (+ 1 addr) image)))
         (w2 (nfix (nth (+ 2 addr) image)))
         (w3 (nfix (nth (+ 3 addr) image)))
         (w4 (nfix (nth (+ 4 addr) image)))
         (packed (acl2::ssv-region image base 640)))
    (implies (and (natp group) (< group 63) (natp pair) (< pair 128)
                  (<= (+ base 640) (len image)) (qpw-wordsp image))
             (and (equal (acl2::ssv-stripe packed (* 2 pair))
                         (logapp 256 w0 (logapp 256 w1 (loghead 128 w2))))
                  (equal (acl2::ssv-stripe packed (+ 1 (* 2 pair)))
                         (logapp 128 (logtail 128 w2) (logapp 256 w3 w4))))))
  :hints (("Goal"
           :use ((:instance fq468-five-model-words-supply-the-two-reference-stripes
                   (words (take 640 (nthcdr (+ 171480 (* 640 group)) image)))))
           :in-theory (e/d (acl2::ssv-region)
                           (acl2::ssv-stripe acl2::ssv-pack-words take nthcdr nth
                            loghead logtail logapp))))
  :rule-classes nil)
