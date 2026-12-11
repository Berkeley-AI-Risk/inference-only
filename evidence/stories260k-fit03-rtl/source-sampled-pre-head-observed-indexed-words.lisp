(in-package "SV")
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-age-two"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-observer-reads-the-exponential-response-from-the-working-edge
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "exp_value" observed-pre) (s03-head-contact "exp_value" pre)))
  :hints (("Goal"
           :use (s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports)
           :in-theory (union-theories '(s260-port-values s03-measured-paths s260-core-pin s260-pin s03-head-contact
                                        (:e svar) (:e endp) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-decoding-the-defined-exponential-rail-keeps-its-unsigned-value
  (implies (unsigned-byte-p 31 value)
    (equal (s260-pin-word value 31 nil) value))
  :hints (("Goal"
           :use ((:instance s03-an-issued-unsigned-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 31) (word value)))
           :in-theory (union-theories '(acl2::loghead-identity (:e natp)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-observed-exponential-response-is-the-exact-final-sampled-reference-issue-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv requested request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       (env (s03-source-edge-environment requested issue-pin common))
       ((mv & issue post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env issue post))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (s03-exponential-response-safe-p fetch)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0)
                  (equal (car issue-pin) 1))
      (equal (s260-pin-word (s260-core-pin "exp_value" observed-pre) 31 nil)
             (cadr (cadr (cadr tx))))))
  :hints (("Goal"
           :use (s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                 (:instance s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand (age 0))
                 s03-the-decoded-sampled-exponential-transaction-returns-its-second-argument
                 (:instance s03-decoding-the-defined-exponential-rail-keeps-its-unsigned-value
                            (value (cadddr (acl2::s03-sampled-decoded-transaction
                                             (acl2::stories260k-fixed-rom) sampled))))
                 (:instance s03-the-observer-reads-the-exponential-response-from-the-working-edge
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      prior fetch-pin (s260-source-configuration))))
                                    request-pin (s260-source-configuration))))
                                  issue-pin (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
