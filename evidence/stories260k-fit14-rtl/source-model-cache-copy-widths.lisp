(in-package "ACL2")

(include-book "cache-source-range/cache-source-range" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-region-prefix/reference-fitted-region-prefix" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "stage-47/reached-product-projection/reached-product-projection" :dir :fit14-model-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s260-the-two-cache-copy-sites-read-the-key-or-value-at-an-a16-coordinate
 (implies (member-equal pc '(38 39))
   (and (equal (car (m5d-layout pc)) 15)
        (equal (m5d-region-blocks pc ell pos) (tp-layer ell pos))
        (equal (m5d-source-block pc ell pos) (car (tp-attend ell pos)))
        (equal (m5d-pc-dim pc ell pos 0) 32)
        (s14-body-does-not-write-bank (cadr (car (tp-attend ell pos))) :k)
        (s14-body-does-not-write-bank (cadr (car (tp-attend ell pos))) :v)))
 :hints (("Goal" :cases ((equal pc 38))
    :in-theory (enable m5d-layout m5d-region-blocks m5d-source-region m5d-source-block m5d-within-block m5d-local-blocks
      m5d-pc-dim tp-layer tp-rms tp-project tp-rope tp-attend tp-block s14-body-does-not-write-bank)
    :do-not-induct t)))
(defthmd s260-a-live-cache-copy-has-a-valid-source-index
 (implies (and (member-equal pc '(38 39)) (m5d-live-coordinate-p pc age i j k ell pos limit))
   (and (natp i) (< i 32) (natp ell) (natp pos)))
 :hints (("Goal" :use (s260-the-two-cache-copy-sites-read-the-key-or-value-at-an-a16-coordinate)
     :in-theory (e/d (m5d-live-coordinate-p m5d-hardware-coordinate-p) (m5d-pc-dim m5d-pc-slot)) :do-not-induct t)))
(defthmd s260-every-reached-cache-copy-reads-a-signed-16-bit-model-source
 (let* ((ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
  (implies (and (member-equal pc '(38 39)) (m5d-live-coordinate-p pc age i j k ell pos limit))
       (and (signed-byte-p 16 (tp-read (list :k i) ram rom tape))
            (signed-byte-p 16 (tp-read (list :v i) ram rom tape)))))
 :hints (("Goal" :cases ((equal pc 38))
      :use (s260-a-live-cache-copy-has-a-valid-source-index s260-the-two-cache-copy-sites-read-the-key-or-value-at-an-a16-coordinate
        m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
        (:instance s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix (ram (s14-reset-layer-entry pos ell rom tape)))
        (:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
          (bank :k) (q i) (n index) (i 0) (block (car (tp-attend ell pos))) (ram (s14-layer-before-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape)))
        (:instance m5dp-every-prefix-of-a-bank-preserving-original-block-preserves-the-bank
          (bank :v) (q i) (n index) (i 0) (block (car (tp-attend ell pos))) (ram (s14-layer-before-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))))
     :in-theory (e/d (s14-layer-before-kv)
         (s14-reference-span signed-byte-p tp-read m5d-computational-prefix-at-site tp-run-plan take tp-attend tp-layer
            s14-body-does-not-write-bank s14-reset-layer-entry m5d-region-blocks m5d-source-block m5d-layout m5d-live-coordinate-p)) :do-not-induct t)))
