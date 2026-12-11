(in-package "SV")
(include-book "source-sampled-head-related-mac-scratch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-mac-ram-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-defined-forty-bit-raw-result-is-the-bit-encoding-of-its-signed-observation
  (implies (integerp raw)
    (equal (loghead 40 (s260-pin-word raw 40 t)) (4vec-zero-ext 40 raw)))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower
                              2vec-p 2vec->val bitops::cancel-logext-under-loghead)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin ,common))))
       (source-next '(mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost)))
       (reference-next `(mv-nth 0 (acl2::ts-cycle pin edge ,rom reference)))
       (index '(acl2::tp-get :index reference))
       (age '(acl2::tp-get :age reference))
       (row `(floor ,index 64))
       (col `(mod ,index 64))
       (ram '(acl2::tp-get :ram reference))
       (tape '(acl2::tp-get :tape reference))
       (after-ram `(acl2::tp-get :ram ,reference-next))
       (after-tape `(acl2::tp-get :tape ,reference-next))
       (raw `(s03-head-contact "result" ,pre))
       (calc `(ifix (+ (acl2::tp-read (list :logit ,row) ,ram ,rom ,tape)
                       (* (acl2::tp-read (list :rom :emb 0 ,row ,col) ,ram ,rom ,tape)
                          (acl2::tp-read (list :n ,col) ,ram ,rom ,tape))))))
    `(defthmd stories260k-fit03-matching-mac-retirement-preserves-the-physical-and-reference-scratch-words
       (implies (and (s03-related-live-head-observer-state-p prior pos ghost reference tx-cursor)
                     (acl2::s03-reference-logit-pin-state-p ,rom pos reference)
                     (acl2::tp-pins-p (list pin)) (equal (car pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p reference))
                     (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane)
                     (equal (s03-physical-logit-row probe prior)
                            (loghead 40 (acl2::tp-read (list :logit probe) ,ram ,rom ,tape)))
                     (equal (s03-physical-final-normalization-word lane prior)
                            (loghead 16 (acl2::tp-read (list :n lane) ,ram ,rom ,tape)))
                     (implies (equal ,age 7)
                       (and (integerp ,raw) (equal (s260-pin-word ,raw 40 t) ,calc))))
         (and (equal (s03-physical-logit-row probe ,source-next)
                     (loghead 40 (acl2::tp-read (list :logit probe) ,after-ram ,rom ,after-tape)))
              (equal (s03-physical-final-normalization-word lane ,source-next)
                     (loghead 16 (acl2::tp-read (list :n lane) ,after-ram ,rom ,after-tape)))))
       :hints (("Goal"
                :use (stories260k-fit03-the-actual-related-mac-successor-frames-normalization-and-writes-only-the-selected-logit
                      (:instance acl2::s03-the-actual-released-reference-mac-clock-updates-only-its-selected-logit-at-retirement
                                 (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom) (acl2::pos pos)
                                 (acl2::s reference) (acl2::probe probe) (acl2::lane lane))
                      (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                 (acl2::pins pin) (acl2::edge edge) (acl2::rom ,rom)
                                 (acl2::s reference) (acl2::field :tape))
                      (:instance s03-a-defined-forty-bit-raw-result-is-the-bit-encoding-of-its-signed-observation
                                 (raw ,raw)))
                :in-theory (union-theories '(s03-related-live-head-observer-state-p (:e equal) (:e member-equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
