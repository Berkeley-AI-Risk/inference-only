; Original final-head logit MAC, seed, and winner operand widths.
(in-package "ACL2")

(include-book "reference-fitted-scratch-post-store" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reached-dot-prefixes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-scalar-token-winner" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
  tp-position tp-layers tp-head tp-layer tp-attend tp-rms tp-project tp-rope
  tp-run-plan tp-run-block tp-count tp-decode tp-transaction tp-read tp-write tp-get
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  s14-run-token-prefix s14-trained-logit-state s14-trained-winner-prefix s14-trained-winner-seed
  m5d-computational-prefix-at-site m5d-fitted-prefix-transaction m5d-literal-site-decode
  m5d-source-block m5d-pc-index m5d-layout m5d-live-coordinate-p (tau-system))))

(local
 (defthm m5d-scratch-logit-mac-live-coordinate
  (implies (m5d-live-coordinate-p 99 age i j k ell pos limit)
    (and (equal ell 0) (natp pos) (natp i) (< i 512) (natp j) (< j 64)
         (equal k 0) (equal (m5d-pc-index 99 ell pos i j k) (+ (* 64 i) j))))
  :rule-classes nil
  :hints (("Goal"
    :in-theory (enable m5d-live-coordinate-p m5d-hardware-coordinate-p m5d-pc-dim
                     m5d-pc-index m5d-flat-index m5d-within-block m5d-body-width
                     m5d-layout m5d-source-block m5d-region-blocks m5d-local-blocks
                     m5d-source-region tp-head tp-rms tp-block)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-logit-mac-site-shape
  (and (equal (m5d-source-block 99 0 pos) (nth 5 (tp-head pos)))
       (equal (take (car (m5d-layout 99)) (m5d-region-blocks 99 0 pos))
              (append (tp-rms :final :x 64 0 pos) (list (nth 4 (tp-head pos))))))
  :hints (("Goal"
    :in-theory (enable m5d-source-block m5d-region-blocks m5d-local-blocks
                       m5d-source-region m5d-layout tp-head tp-rms tp-block take nth nthcdr)
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-logit-mac-starts-at-the-normalized-and-cleared-head
  (let* ((rom (stories260k-fixed-rom))
         (entry (s14-run-token-prefix (1+ pos) 0 nil rom tape))
         (norm (tp-run-plan (tp-rms :final :x 64 0 pos) entry rom tape))
         (clear (nth 4 (tp-head pos)))
         (mac (nth 5 (tp-head pos)))
         (cleared (tp-run-block (tp-count clear) clear norm rom tape)))
    (implies (natp pos)
      (equal (m5d-computational-prefix-at-site 99 index 0 pos rom tape)
             (s14-reference-span index 0 mac cleared rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
            (pc 99) (ell 0) (rom (stories260k-fixed-rom)))
          m5d-scratch-logit-mac-site-shape)
    :expand ((:free (blk st) (tp-run-plan (list blk) st (stories260k-fixed-rom) tape))
             (:free (st) (tp-run-plan nil st (stories260k-fixed-rom) tape)))
    :in-theory (e/d (m5d-run-plan-append) (m5d-region-blocks take))
    :do-not-induct t))))

(local
 (defthmd m5d-scratch-logit-original-mac-transaction
  (let* ((rom (stories260k-fixed-rom)) (index (+ (* 64 i) j))
         (ram (m5d-computational-prefix-at-site 99 index 0 pos rom tape))
         (dst (list :logit i)) (src (list :n j)) (w (list :rom :emb 0 i j))
         (args (list (list dst (tp-read dst ram rom tape))
                     (list w (tp-read w ram rom tape))
                     (list src (tp-read src ram rom tape)))))
    (implies (and (natp i) (< i 512) (natp j) (< j 64))
      (equal (tp-transaction (tp-decode (m5d-source-block 99 0 pos) index) ram rom tape)
             (list :mac args dst (tp-value :mac args)))))
  :hints (("Goal"
    :use (m5d-scratch-logit-mac-site-shape
          (:instance s14-tied-embedding-projection-transaction
            (i (+ (* 64 i) j)) (ram (m5d-computational-prefix-at-site 99 (+ (* 64 i) j) 0 pos (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom)))
          (:instance s14-projection-mac-at-every-coordinate
            (w :emb) (r i) (rows 512) (cols 64) (src :n) (dst :logit)
            (div 1) (ell 0) (ram (m5d-computational-prefix-at-site 99 (+ (* 64 i) j) 0 pos (stories260k-fixed-rom) tape)) (rom (stories260k-fixed-rom))))
    :in-theory (enable tp-value s14-m1-op)
    :do-not-induct t))))


(defthmd m5d-fitted-logit-scratch-mac-accumulator-and-write-fit
  (let* ((rom (stories260k-fixed-rom))
         (tx (m5d-fitted-prefix-transaction 99 i j k ell pos rom tape)))
    (implies (m5d-live-coordinate-p 99 age i j k ell pos limit)
      (and (m5d-scratch-write-fits tx)
           (m5d-scratch-arguments-fit :logit (cadr tx)))))
  :hints (("Goal"
    :use (m5d-scratch-logit-mac-live-coordinate m5d-scratch-logit-original-mac-transaction
          (:instance m5d-scratch-logit-mac-starts-at-the-normalized-and-cleared-head
            (index (+ (* 64 i) j)))
          (:instance m5d-scratch-logit-mac-starts-at-the-normalized-and-cleared-head
            (index (+ 1 (* 64 i) j)))
          (:instance m5d-original-scratch-value-after-the-next-prefix-store
            (pc 99) (ell 0) (index (+ (* 64 i) j)) (rom (stories260k-fixed-rom)))
          (:instance s14-every-partial-accumulator-in-all-512-trained-logits-fits-the-physical-bank
            (q i) (n j) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape)))
          (:instance s14-every-partial-accumulator-in-all-512-trained-logits-fits-the-physical-bank
            (q i) (n (1+ j)) (ram (s14-run-token-prefix (1+ pos) 0 nil (stories260k-fixed-rom) tape))))
    :in-theory (e/d (m5d-fitted-prefix-transaction m5d-scratch-write-fits m5d-scratch-value-fits
                     m5d-scratch-arguments-fit m5d-scratch-type tp-value m5d-original-tp-read-is-integer)
                    (s14-m1-op s14-dot-scan s14-project-terms signed-byte-p))
    :do-not-induct t)))
