(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-indexed-reference-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "../stage-47/reference-fitted-scalar-contract/reference-fitted-scalar-contract"
              :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reached-embedding-token-entry/reached-embedding-token-entry"
              :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-reference-embedding-site-uses-the-token-word-as-its-rom-row
  (let* ((decoded (acl2::m5d-literal-site-decode 1 i 0 0 0 pos))
         (tx (acl2::tp-transaction decoded ram rom tape))
         (token (acl2::tp-read '(:token) ram rom tape))
         (key (list :rom :emb 0 token i)))
    (implies (natp i)
      (and (equal (caadr tx) (list '(:token) token))
           (equal (acl2::tp-reads (last (cadr tx)) owner)
                  (list (list :read owner key (acl2::tp-read key ram rom tape)))))))
  :hints (("Goal"
           :in-theory (e/d (acl2::m5d-literal-site-decode acl2::m5d-loop-bindings acl2::m5d-source-block
                            acl2::m5d-within-block acl2::m5d-layout acl2::m5d-local-blocks
                            acl2::m5d-region-blocks acl2::m5d-source-region acl2::m5d-prefix-blocks
                            acl2::tp-position acl2::tp-block acl2::tp-transaction acl2::tp-args
                            acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get
                            acl2::tp-reads last)
                           (acl2::tp-layers acl2::tp-read acl2::tp-value))
           :do-not-induct t))))

(local (defthmd s03-the-sampled-tape-coefficient-address-is-a-nine-bit-token
  (implies (and (acl2::m5dp-token-list-p tape) (natp pos))
    (unsigned-byte-p 9 (ifix (nth pos tape))))
  :hints (("Goal" :induct (nth pos tape)
           :in-theory (enable acl2::m5dp-token-list-p unsigned-byte-p nth)))))

(defthmd s03-the-sampled-reference-embedding-wait-clock-reads-the-coefficient-for-the-exact-tape-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 1 1 i 0 0 0 pos limit))
       (ram (acl2::tp-get :ram sampled))
       (tape (acl2::tp-get :tape sampled))
       (token (ifix (nth pos tape)))
       (owner (acl2::tp-get :owner sampled))
       (key (list :rom :emb 0 token i))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp i) (natp pos)
                  (acl2::m5dp-token-list-p tape))
      (and (unsigned-byte-p 9 token)
           (equal (caadr tx) (list '(:token) token))
           (equal (mv-nth 1 (acl2::ts-core-clock rom sampled))
                  (list (list :read owner key (acl2::tp-read key ram rom tape)))))))
  :hints (("Goal"
           :use ((:instance m5d-running-hardware-has-the-source-coordinate
                            (pc 1) (age 1) (j 0) (k 0) (ell 0))
                 (:instance stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                            (pc 1) (age 1) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::m5d-live-prefix-transaction-is-the-literal-site-transaction
                            (acl2::pc 1) (acl2::age 1) (acl2::i i) (acl2::j 0) (acl2::k 0)
                            (acl2::ell 0) (acl2::pos pos) (acl2::limit limit)
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::m5dp-the-original-embedding-at-every-index-uses-the-token-from-that-tape-position
                            (acl2::pos pos) (acl2::ell 0) (acl2::index (acl2::m5d-pc-index 1 0 pos i 0 0))
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-reference-embedding-site-uses-the-token-word-as-its-rom-row
                            (ram (acl2::m5d-computational-prefix-at-site 1 (acl2::m5d-pc-index 1 0 pos i 0 0)
                                   0 pos (acl2::stories260k-fixed-rom) (acl2::tp-get :tape sampled)))
                            (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape sampled))
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-the-sampled-tape-coefficient-address-is-a-nine-bit-token
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-aligned-sampled-reference-wait-clock-reports-the-indexed-rom-read
                            (pc 1) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p acl2::m5d-fitted-prefix-transaction
                                          acl2::tp-read member-equal car-cons cdr-cons (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
