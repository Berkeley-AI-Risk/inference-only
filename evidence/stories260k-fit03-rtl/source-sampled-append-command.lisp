(in-package "SV")
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-append-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-append-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-packet-opcode-position-is-the-second-list-element
  (equal (nth 1 words) (cadr words))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-reference-append-token-is-decoded-from-the-old-four-byte-prefix
  (b* ((partial (acl2::tp-get :partial sampled))
       ((mv packet & &) (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled)) partial (acl2::tp-get :wait sampled)))
       (token (acl2::s03-sampled-reference-append-token sampled)))
    (implies token
      (and (consp packet) (equal (cadr packet) 0) (equal (acl2::tp-kind packet) 0)
           (equal (acl2::tp-token packet) token) (unsigned-byte-p 9 token)
           (equal (len partial) 4) (equal (cadr partial) 0)
           (<= (nth 3 partial) 15)
           (equal token (+ (nfix (nth 2 partial)) (* 256 (nfix (nth 3 partial))))))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 1) (x (acl2::tp-get :partial sampled))
                            (y (list (nth 6 (acl2::tp-get :rx sampled))))))
           :in-theory (e/d (acl2::s03-sampled-reference-append-token acl2::ts-parse acl2::tp-kind
                            acl2::tp-token acl2::nth-of-append s03-the-packet-opcode-position-is-the-second-list-element)
                           (acl2::tp-crc acl2::tp-get nth append))
           :do-not-induct t))))

(local (defthmd s03-the-idle-append-actions-request-the-tape-write-and-success-reply
  (implies (and (consp packet) (equal (cadr packet) 0) (equal (acl2::tp-kind packet) 0)
                (unsigned-byte-p 9 (acl2::tp-token packet)) (< length 128))
    (equal (s03-reference-packet-command-effects packet length 0 0 0 winner)
           '(0 0 1 0 0 1 0 #x80)))
  :hints (("Goal"
           :in-theory (enable s03-reference-packet-command-effects
                              unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-four-byte-append-header-reads-the-old-packet-data-on-the-physical-pins
  (implies (and (s03-physical-packet-header-state-p pre partial wait length core sample done winner)
                (equal (len partial) 4) (equal (cadr partial) 0) (<= (nth 3 partial) 15))
    (and (equal (s260-pin "low_byte" pre) (nth 2 partial))
         (equal (s260-pin "high_byte" pre) (nth 3 partial))
         (unsigned-byte-p 8 (nth 2 partial))
         (unsigned-byte-p 4 (nth 3 partial))))
  :hints (("Goal"
           :in-theory (e/d (s03-physical-packet-header-state-p s03-parser-prefix-matches-registers-p
                            s03-measured-paths s260-pin unsigned-byte-p integer-range-p)
                           (svex-env-lookup s03-parser-prefix-p))
           :do-not-induct t))))

(local (defthmd s03-the-append-header-bytes-transfer-from-the-source-to-the-expanded-observation
  (b* (((mv & pre &) (s03-source-edge env))
       ((mv & work &) (s03-work-edge env)))
    (and (equal (s260-pin "low_byte" work) (s260-pin "low_byte" pre))
         (equal (s260-pin "high_byte" work) (s260-pin "high_byte" pre))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("low_byte" "high_byte"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-known-measured-paths-p) (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-packet-with-the-reply-masked-cannot-have-the-append-acknowledgment-kind
  (not (equal (append (take 6 outputs) '(nil nil)) '(0 0 1 0 0 1 0 #x80)))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 7) (x (take 6 outputs)) (y '(nil nil))))
           :in-theory (e/d (acl2::len-of-take) (acl2::nth-of-append))))))

(local (defthm s03-an-append-with-a-reply-has-the-full-defined-vector-of-packet-outputs
  (implies (equal (s03-packet-observable-effects outputs) '(0 0 1 0 0 1 0 #x80))
    (equal outputs '(0 0 1 0 0 1 0 #x80)))
  :hints (("Goal"
           :use (s03-a-packet-with-the-reply-masked-cannot-have-the-append-acknowledgment-kind)
           :in-theory (enable s03-packet-observable-effects)))
  :rule-classes nil))

(local (defthmd s03-normalizing-the-two-unsigned-append-header-bytes-keeps-the-packed-value
  (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 4 hi))
    (equal (+ (nfix lo) (* 256 (nfix hi))) (+ lo (* 256 hi))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(defthmd s03-a-released-reference-append-drives-the-physical-tape-token-and-success-reply
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (token (acl2::s03-sampled-reference-append-token sampled)))
    (implies (and (equal (car pins) 1) token (< length 128)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial physical-wait length 0 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait (acl2::tp-get :wait sampled))))
      (and (unsigned-byte-p 9 token)
           (equal (s260-pin "argument" pre) token)
           (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 1 0 0 1 0 #x80)))))
  :hints (("Goal"
           :use (s03-the-reference-append-token-is-decoded-from-the-old-four-byte-prefix
                 (:instance s03-the-idle-append-actions-request-the-tape-write-and-success-reply
                            (packet (mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                  (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))))
                 (:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (reference-wait (acl2::tp-get :wait sampled)) (core-busy 0) (sampler-busy 0) (done 0))
                 (:instance s03-a-four-byte-append-header-reads-the-old-packet-data-on-the-physical-pins
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (partial (acl2::tp-get :partial sampled)) (wait physical-wait)
                            (core 0) (sample 0) (done 0))
                 (:instance s03-the-append-header-bytes-transfer-from-the-source-to-the-expanded-observation
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-normalizing-the-two-unsigned-append-header-bytes-keeps-the-packed-value
                            (lo (nth 2 (acl2::tp-get :partial sampled)))
                            (hi (nth 3 (acl2::tp-get :partial sampled))))
                 (:instance s03-the-measured-normal-packet-argument-is-the-typed-low-and-high-header-bytes
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-an-append-with-a-reply-has-the-full-defined-vector-of-packet-outputs
                            (outputs (s03-measured-paths *s03-packet-output-paths*
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p)
                                        (:e equal) (:e eql))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
