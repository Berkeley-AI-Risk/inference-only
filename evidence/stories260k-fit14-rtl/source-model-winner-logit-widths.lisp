(in-package "ACL2")

(include-book "stage-47/reference-fitted-scalar-token-winner/reference-fitted-scalar-token-winner" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-position tp-layers tp-head tp-layer tp-attend tp-rms tp-project tp-rope
  tp-run-plan tp-run-block tp-decode tp-transaction tp-read tp-write tp-get
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  s14-run-token-prefix s14-trained-logit-state s14-trained-winner-prefix s14-trained-winner-seed
  m5d-computational-prefix-at-site m5d-fitted-prefix-transaction m5d-literal-site-decode
  m5d-source-block m5d-pc-index m5d-layout m5d-live-coordinate-p (tau-system))))
; The four local head-layout and prefix lemmas follow the released
; reference-fitted-scalar-token-winner numerical book. They identify the
; original logit read used here and the scalar writes in that book.
(local
 (defthm s260-live-winner-pcs-use-the-literal-head-coordinates
  (implies (and (member-eq pc '(100 101 102 103))
                (m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (equal ell 0) (natp pos) (natp i) (< i 512) (equal j 0) (equal k 0)
         (equal (m5d-pc-index pc ell pos i j k)
                (case pc (100 0) (101 1) (102 (* 2 i)) (otherwise (+ 1 (* 2 i)))))))
  :rule-classes nil
  :hints (("Goal" :cases ((equal pc 100) (equal pc 101) (equal pc 102) (equal pc 103))
    :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                       m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width
                       m5d-layout m5d-source-block m5d-region-blocks m5d-local-blocks
                       m5d-source-region tp-head tp-rms tp-block)
    :do-not-induct t))))

(local
 (defthmd s260-fitted-winner-head-shape
  (implies (member-equal pc '(100 102 103))
    (and (equal (m5d-source-block pc 0 pos)
                (if (equal pc 100) (nth 6 (tp-head pos)) (s14-final-winner-block pos)))
         (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc 0 pos))
                (if (equal pc 100)
                    (take 6 (tp-head pos))
                  (append (take 6 (tp-head pos)) (list (nth 6 (tp-head pos))))))))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :in-theory (enable m5d-source-block m5d-region-blocks m5d-local-blocks m5d-source-region
                       m5d-layout tp-head tp-rms tp-block s14-final-winner-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd s260-fitted-winner-seed-and-fold-are-the-real-head-blocks
  (let* ((rom (stories260k-fixed-rom))
         (entry (s14-run-token-prefix (1+ pos) 0 nil rom tape)))
    (implies (and (natp pos) (member-equal pc '(100 102 103)))
      (equal (m5d-computational-prefix-at-site pc index 0 pos rom tape)
             (if (equal pc 100)
                 (s14-reference-span index 0 (nth 6 (tp-head pos))
                    (s14-trained-logit-state pos entry tape) rom tape)
               (s14-reference-span index 0 (s14-final-winner-block pos)
                    (s14-trained-winner-seed pos entry tape) rom tape)))))
  :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (ell 0) (rom (stories260k-fixed-rom)))
          s260-fitted-winner-head-shape
          (:instance s14-head-seeds-best-with-logit-zero-and-winner-with-index-zero
            (ram (s14-trained-logit-state pos (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape) tape))
            (rom (stories260k-fixed-rom))))
    :expand ((:free (blk st) (tp-run-plan (list blk) st (stories260k-fixed-rom) tape))
             (:free (st) (tp-run-plan nil st (stories260k-fixed-rom) tape)))
    :in-theory (e/d (m5d-run-plan-append s14-trained-logit-state s14-trained-winner-seed)
                    (tp-run-plan tp-count s14-reference-span m5d-region-blocks take))
    :do-not-induct t))))

(local
 (defthmd s260-winner-prefix-reads-the-trained-logit
  (let* ((rom (stories260k-fixed-rom))
         (seed (s14-trained-winner-seed pos entry tape))
         (ram (s14-reference-span n 0 (s14-final-winner-block pos) seed rom tape)))
    (equal (tp-read (list :logit i) ram rom tape)
           (tp-read (list :logit i) (s14-trained-logit-state pos entry tape) rom tape)))
  :hints (("Goal"
    :use ((:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
            (bank :logit) (q i) (i 0) (block (s14-final-winner-block pos))
            (ram (s14-trained-winner-seed pos entry tape)) (rom (stories260k-fixed-rom))))
    :in-theory (enable s14-trained-winner-seed s14-final-winner-block tp-block
                       s14-body-does-not-write-bank s14-read-an-indexed-bank-survives-different-bank-write)
    :do-not-induct t))))

(defthmd s260-the-head-seed-and-winner-scan-read-a-signed-forty-bit-trained-logit
 (let* ((rom (stories260k-fixed-rom))
        (ram (m5d-computational-prefix-at-site pc (m5d-pc-index pc ell pos i j k) ell pos rom tape))
        (word (tp-read (list :logit (if (equal pc 100) 0 i)) ram rom tape)))
  (implies (and (member-equal pc '(100 102 103)) (m5d-live-coordinate-p pc age i j k ell pos limit))
            (signed-byte-p 40 word)))
 :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :use (s260-live-winner-pcs-use-the-literal-head-coordinates
        (:instance s260-fitted-winner-seed-and-fold-are-the-real-head-blocks (index (m5d-pc-index pc ell pos i j k)))
        (:instance s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
          (token 0) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
        (:instance s14-all-512-real-trained-logits-fit-their-banks-from-arbitrary-ram
          (token i) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
        (:instance s260-winner-prefix-reads-the-trained-logit (n (m5d-pc-index pc ell pos i j k))
          (entry (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape))))
    :in-theory (e/d (s14-empty-reference-span s14-trained-logit-state) (signed-byte-p unsigned-byte-p m5d-region-blocks take))
    :do-not-induct t)))

(defthmd s260-the-trained-logit-index-at-a-live-winner-site-is-natural
 (implies (and (member-equal pc '(100 102 103)) (m5d-live-coordinate-p pc age i j k ell pos limit)) (natp i))
 :hints (("Goal" :cases ((equal pc 100) (equal pc 102) (equal pc 103))
    :use s260-live-winner-pcs-use-the-literal-head-coordinates
    :in-theory (union-theories '(member-equal (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)))))
