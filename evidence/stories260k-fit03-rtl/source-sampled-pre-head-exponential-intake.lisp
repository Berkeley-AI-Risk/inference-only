(in-package "SV")
(include-book "source-sampled-pre-head-exponential-operand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-the-released-exponential-intake-and-request-produce-the-active-sampled-reference-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & request response) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (value (cadddr tx)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0))
      (and (s260-exp-encoded-word-p value)
           (equal (s03-measured-paths '(("core" . "exp_valid") ("core" . "exp_value") ("core" . "exp_fault")) response)
                  (list 1 value 0)))))
  :hints (("Goal"
           :use ((:instance s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand (age 0))
                 s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
                 (:instance s03-a-released-exponential-request-delivers-the-exact-sampled-transaction-word
                            (pin request-pin)
                            (prior (mv-nth 0 (s03-work-edge
                                              (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
