(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "kv-clock-source/kv-clock-source" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cache-source-range/cache-source-range" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-region-prefix/reference-fitted-region-prefix" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-a-cache-copy-site-starts-at-the-first-attention-block-after-fifteen-layer-blocks
  (implies (member-equal pc '(38 39))
    (and (equal (acl2::m5d-source-block pc ell pos) (car (acl2::tp-attend ell pos)))
         (equal (take (car (acl2::m5d-layout pc)) (acl2::m5d-region-blocks pc ell pos))
                (take 15 (acl2::tp-layer ell pos)))))
  :hints (("Goal"
           :cases ((equal pc 38))
           :in-theory (enable acl2::m5d-layout acl2::m5d-source-block acl2::m5d-local-blocks
                              acl2::m5d-region-blocks acl2::m5d-source-region
                              acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope
                              acl2::tp-attend acl2::tp-block member-equal nth nthcdr take)
           :do-not-induct t))))

(local (defthmd s03-a-cache-fill-body-has-no-key-or-value-source-destination
  (implies (member-equal bank '(:k :v))
    (acl2::s14-body-does-not-write-bank (cadr (car (acl2::tp-attend ell pos))) bank))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-attend acl2::tp-block
                                        acl2::s14-body-does-not-write-bank
                                        car-cons cdr-cons (:e equal) (:e endp) member-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-bank-absent-from-a-body-is-absent-at-any-instruction-index
  (implies (and bank (acl2::s14-body-does-not-write-bank body bank))
    (not (equal (caadr (nth i body)) bank)))
  :hints (("Goal" :induct (nth i body)
           :in-theory (enable acl2::s14-body-does-not-write-bank nth)))))

(local (defthmd s03-a-cache-fill-copy-writes-neither-of-its-source-banks
  (implies (member-equal bank '(:k :v))
    (not (equal (car (nth 2 (acl2::tp-transaction
                             (acl2::tp-decode (car (acl2::tp-attend ell pos)) index) ram rom tape)))
                bank)))
  :hints (("Goal"
           :use (s03-a-cache-fill-body-has-no-key-or-value-source-destination
                 (:instance acl2::s14-m1-decode-and-transaction-preserve-destination-bank
                            (acl2::block (car (acl2::tp-attend ell pos)))
                            (acl2::i index) (acl2::ram ram) (acl2::rom rom) (acl2::tape tape))
                 (:instance s03-a-bank-absent-from-a-body-is-absent-at-any-instruction-index
                            (body (cadr (car (acl2::tp-attend ell pos))))
                            (i (mod (nfix index) (max 1 (len (cadr (car (acl2::tp-attend ell pos)))))))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-cache-fill-copy-preserves-each-source-word
  (b* ((key (list bank lane))
       (transaction (acl2::tp-transaction (acl2::tp-decode (car (acl2::tp-attend ell pos)) index)
                                           ram rom tape)))
    (implies (member-equal bank '(:k :v))
      (equal (acl2::tp-read key (acl2::tp-write (nth 2 transaction) (nth 3 transaction) ram) rom tape)
             (acl2::tp-read key ram rom tape))))
  :hints (("Goal"
           :use (s03-a-cache-fill-copy-writes-neither-of-its-source-banks
                 (:instance acl2::s14-read-an-indexed-bank-survives-different-bank-write
                            (acl2::addr (list bank lane))
                            (acl2::dst (nth 2 (acl2::tp-transaction
                                               (acl2::tp-decode (car (acl2::tp-attend ell pos)) index) ram rom tape)))
                            (acl2::value (nth 3 (acl2::tp-transaction
                                                 (acl2::tp-decode (car (acl2::tp-attend ell pos)) index) ram rom tape)))
                            (acl2::ram ram) (acl2::rom rom) (acl2::tape tape)))
           :in-theory (union-theories '(member-equal car-cons cdr-cons (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-earlier-cache-fill-copies-preserve-the-key-and-value-source-lanes
  (implies (member-equal bank '(:k :v))
    (equal (acl2::tp-read (list bank lane)
             (acl2::s14-reference-span count index (car (acl2::tp-attend ell pos)) ram rom tape) rom tape)
           (acl2::tp-read (list bank lane) ram rom tape)))
  :hints (("Goal"
           :induct (acl2::s14-reference-span count index (car (acl2::tp-attend ell pos)) ram rom tape)
           :in-theory (union-theories '(acl2::s14-reference-span
                                        s03-a-cache-fill-copy-preserves-each-source-word)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-canonical-cache-copy-prefix-supplies-a-signed-sixteen-bit-source-word
  (b* ((prefix (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape))
       (key (list bank lane)))
    (implies (and (member-equal pc '(38 39)) (member-equal bank '(:k :v))
                  (natp ell) (natp pos) (natp lane) (< lane 32))
      (signed-byte-p 16 (acl2::tp-read key prefix rom tape))))
  :hints (("Goal"
           :use (s03-a-cache-copy-site-starts-at-the-first-attention-block-after-fifteen-layer-blocks
                 (:instance acl2::m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                            (acl2::pc pc) (acl2::index index) (acl2::ell ell) (acl2::pos pos)
                            (acl2::rom rom) (acl2::tape tape))
                 (:instance s03-earlier-cache-fill-copies-preserve-the-key-and-value-source-lanes
                            (count index) (index 0)
                            (ram (acl2::s14-layer-before-kv ell pos (acl2::s14-reset-layer-entry pos ell rom tape) rom tape)))
                 (:instance acl2::s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
                            (acl2::i lane) (acl2::ell ell) (acl2::pos pos) (acl2::rom rom) (acl2::tape tape)
                            (acl2::ram (acl2::s14-reset-layer-entry pos ell rom tape))))
           :in-theory (union-theories '(acl2::s14-layer-before-kv member-equal (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-key-and-value-retirement-sites-have-exactly-thirty-two-source-lanes
  (implies (and (member-equal pc '(38 39)) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
    (and (natp ell) (natp pos) (natp i) (< i 32)))
  :hints (("Goal"
           :use ((:instance acl2::m5d-kv-cursor-uses-exact-store-and-read-sites
                            (acl2::pc pc) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)))
           :in-theory (e/d (acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
                            acl2::m5d-kv-source-row member-equal)
                           (acl2::m5d-source-block acl2::tp-attend acl2::m5d-pc-dim))
           :do-not-induct t))))

(defthmd s03-the-reached-sampled-cache-copy-stores-its-signed-sixteen-bit-key-or-value
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (bank (if (equal pc 39) :vc :kc))
       (source (if (equal pc 39) :v :k))
       (index (acl2::m5d-pc-index pc ell pos i j k))
       (tape (acl2::tp-get :tape sampled))
       (prefix (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (value (acl2::tp-read (list source i) prefix rom tape)))
    (implies (and (member-equal pc '(38 39))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (and (equal transaction (list :copy (list (list (list source i) value)) (list bank ell pos i) value))
           (signed-byte-p 16 value))))
  :hints (("Goal"
           :use (m5d-running-hardware-has-the-source-coordinate
                 stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                 s03-the-key-and-value-retirement-sites-have-exactly-thirty-two-source-lanes
                 (:instance acl2::m5d-cache-copy-is-the-current-actual-source-transaction
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::ram (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k)
                                       ell pos rom (acl2::tp-get :tape sampled)))
                            (acl2::rom rom) (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::m5d-actual-m1-cache-copy-value-and-destination
                            (acl2::valuep (equal pc 39)) (acl2::ell ell) (acl2::pos pos) (acl2::lane i)
                            (acl2::ram (acl2::m5d-computational-prefix-at-site pc (acl2::m5d-pc-index pc ell pos i j k)
                                       ell pos rom (acl2::tp-get :tape sampled)))
                            (acl2::rom rom) (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-canonical-cache-copy-prefix-supplies-a-signed-sixteen-bit-source-word
                            (bank (if (equal pc 39) :v :k)) (lane i) (index (acl2::m5d-pc-index pc ell pos i j k))
                            (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::m5d-cursor-transaction member-equal car-cons cdr-cons
                                        (:e equal) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
