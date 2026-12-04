; The frozen K/V STORE source is saturated before the cache ingest block.
(in-package "ACL2")

(include-book "reference-fitted-scratch-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "reached-attention" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "kv-clock-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable tp-read tp-write tp-transaction tp-decode
  s14-reference-span s14-reference-span-is-the-m1-block-suffix
  m5d-computational-prefix-at-site tp-run-plan tp-layer tp-attend
  m5d-pc-index m5d-source-block m5d-fitted-prefix-transaction (tau-system))))

(local
 (defthmd m5d-completed-cache-pairs-preserve-the-projection-source
   (implies (member-eq bank '(:k :v))
     (equal (tp-read (list bank lane) (s14-kv-copy-rows count i ell pos ram rom tape) rom tape)
            (tp-read (list bank lane) ram rom tape)))
   :hints (("Goal"
     :induct (s14-kv-copy-rows count i ell pos ram rom tape)
     :in-theory (enable s14-kv-copy-rows s14-copy-current-kv
                       s14-read-an-indexed-bank-survives-different-bank-write)))))

(local
 (defthmd m5d-cache-copy-prefix-preserves-both-signed16-input-banks
   (implies (and (natp i) (< i 32) (natp ell) (natp pos) (member-eq bank '(:k :v)))
     (equal (tp-read (list bank lane)
              (s14-reference-span (+ (* 2 i) (if valuep 1 0)) 0
                (car (tp-attend ell pos)) ram rom tape) rom tape)
            (tp-read (list bank lane) ram rom tape)))
   :hints (("Goal"
     :cases (valuep)
     :use ((:instance s14-cache-copy-order-matches-the-real-block (n i) (i 0))
           (:instance s14-reference-span-split
             (n (* 2 i)) (m 1) (i 0) (block (car (tp-attend ell pos))))
           (:instance m5d-completed-cache-pairs-preserve-the-projection-source
             (count i) (i 0))
           (:instance m5d-actual-m1-cache-copy-value-and-destination
             (valuep nil) (lane i) (ram (s14-kv-copy-rows i 0 ell pos ram rom tape))))
     :expand ((:free (idx state)
                (s14-reference-span 1 idx (car (tp-attend ell pos)) state rom tape)))
     :in-theory (enable m5d-source-kv-copy s14-read-an-indexed-bank-survives-different-bank-write)
     :do-not-induct t))))

(local
 (defthmd m5d-cache-store-site-starts-at-the-original-ingest-block
   (implies (member-eq pc '(38 39))
     (and (equal (m5d-source-block pc ell pos) (car (tp-attend ell pos)))
          (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                 (take 15 (tp-layer ell pos)))))
   :hints (("Goal"
     :in-theory (enable m5d-source-block m5d-layout m5d-region-blocks m5d-local-blocks
                       m5d-source-region tp-layer tp-rms tp-project tp-rope tp-attend tp-block)
     :do-not-induct t))))

(local
 (defthmd m5d-cache-store-width-cursor-coordinates
   (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                 (or (equal pc 38) (equal pc 39)))
     (and (natp i) (< i 32) (natp ell) (natp pos)
          (equal (m5d-pc-index pc ell pos i j k) (+ (* 2 i) (if (equal pc 39) 1 0)))))
   :hints (("Goal"
     :cases ((equal pc 38))
     :use m5d-kv-cursor-uses-exact-store-and-read-sites
     :in-theory (union-theories '(m5d-live-coordinate-p m5d-hardware-coordinate-p
          m5d-kv-source-row m5d-pc-index m5d-flat-index natp (:e equal)
          (:e <) (:e binary-+) (:e binary-*) (:e member-equal)
          distributivity commutativity-of-+ commutativity-of-* associativity-of-+
          associativity-of-* times-zero fix (:e acl2-numberp) rationalp-implies-acl2-numberp
          acl2::unicity-of-1 acl2::unicity-of-0)
       (theory 'minimal-theory))
     :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t))))

(local
 (defthmd m5d-fitted-cache-store-prefix-retains-the-projection-word
   (let* ((bank (if (equal pc 39) :v :k))
          (index (m5d-pc-index pc ell pos i j k))
          (ram (m5d-computational-prefix-at-site pc index ell pos rom tape))
          (start (s14-layer-before-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape)))
     (implies (and (natp i) (< i 32) (natp ell) (natp pos)
                   (or (equal pc 38) (equal pc 39))
                   (equal index (+ (* 2 i) (if (equal pc 39) 1 0))))
       (equal (tp-read (list bank i) ram rom tape)
              (tp-read (list bank i) start rom tape))))
   :hints (("Goal"
     :cases ((equal pc 38))
     :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
              (index (m5d-pc-index pc ell pos i j k)))
           m5d-cache-store-site-starts-at-the-original-ingest-block
           (:instance m5d-cache-copy-prefix-preserves-both-signed16-input-banks
              (valuep (equal pc 39)) (bank (if (equal pc 39) :v :k)) (lane i)
              (ram (s14-layer-before-kv ell pos (s14-reset-layer-entry pos ell rom tape) rom tape))))
     :in-theory (union-theories '(s14-layer-before-kv (:e <) (:e equal) (:e member-equal) (:e natp))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd m5d-exact-original-cache-store-prefix-value-fits-signed16
  (implies (and (m5d-live-coordinate-p pc age i j k ell pos limit)
                (member-eq pc '(38 39)))
    (signed-byte-p 16 (nth 3 (m5d-fitted-prefix-transaction pc i j k ell pos rom tape))))
  :hints (("Goal"
    :cases ((equal pc 38))
    :use (m5d-cache-store-width-cursor-coordinates
          m5d-fitted-cache-store-prefix-retains-the-projection-word
          (:instance m5d-cache-copy-is-the-current-actual-source-transaction
            (ram (m5d-computational-prefix-at-site pc
                   (m5d-pc-index pc ell pos i j k) ell pos rom tape)))
          (:instance s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
            (ram (s14-reset-layer-entry pos ell rom tape))))
    :in-theory (union-theories '(m5d-fitted-prefix-transaction m5d-cursor-transaction
          m5d-actual-m1-cache-copy-value-and-destination
          nth (:e nth) (:e member-equal) member-equal (:e equal) (:e zp)
          (:e binary-+) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

(defthmd m5d-reached-original-cache-store-retains-the-signed16-value
  (let ((ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (member-eq pc '(38 39)) (tp-get :plan ref) (posp (tp-get :age ref)))
      (signed-byte-p 16 (nth 3 (tp-get :txn ref)))))
  :hints (("Goal"
    :use (m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
          m5d-original-positive-age-retains-the-scratch-retirement-transaction
          (:instance m5d-exact-original-cache-store-prefix-value-fits-signed16
            (tape (tp-get :tape (car (m5d-reference-cache-shadows-through
                                        history edge rom (tp-reset) nil nil))))))
    :in-theory (union-theories '(m5d-original-scratch-site-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
