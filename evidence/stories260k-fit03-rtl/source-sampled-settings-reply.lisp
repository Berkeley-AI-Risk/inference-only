(in-package "SV")
(include-book "reference-sampled-settings-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(defthmd s03-a-visible-decoder-reply-is-the-full-measured-command-vector
  (implies (equal (nth 5 (s03-packet-observable-effects raw)) 1)
    (equal (s03-packet-observable-effects raw) raw))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 5) (x (take 6 raw)) (y '(nil nil))))
           :in-theory (e/d (s03-packet-observable-effects acl2::len-of-take acl2::nth-of-take)
                           (acl2::nth-of-append))
           :do-not-induct t)))

(local (defthmd s03-a-settings-reply-vector-asserts-the-seed-write-and-response-contacts
  (implies (equal (s03-measured-paths *s03-packet-output-paths* pre) '(0 0 0 0 1 1 2 #x83))
    (and (equal (s260-pin "clear" pre) 0)
         (equal (s260-pin "append_ok" pre) 0)
         (equal (s260-pin "start" pre) 0)
         (equal (s260-pin "seed_write" pre) 1)
         (equal (s260-pin "respond" pre) 1)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e equal) (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-reference-settings-command-drives-the-physical-seed-write-and-reply
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-configured-source-edge prior pins common))
       ((mv & expanded &) (s03-work-edge env))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled)))
    (implies (and (equal (car pins) 1)
                  (s03-reference-accepts-settings-p sampled)
                  (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p pre partial wait 0 0 0 0 winner))
      (and (equal (s03-measured-paths *s03-packet-output-paths* expanded) '(0 0 0 0 1 1 2 #x83))
           (equal (s260-pin "clear" expanded) 0)
           (equal (s260-pin "append_ok" expanded) 0)
           (equal (s260-pin "start" expanded) 0)
           (equal (s260-pin "seed_write" expanded) 1)
           (equal (s260-pin "respond" expanded) 1))))
  :hints (("Goal"
           :use (s03-the-reference-settings-checksum-selects-the-seed-write-and-version-two-reply
                 (:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                            (partial (acl2::tp-get :partial sampled))
                            (physical-wait (acl2::tp-get :wait sampled))
                            (reference-wait (acl2::tp-get :wait sampled))
                            (length 0) (core-busy 0) (sampler-busy 0) (done 0))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-packet-output-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-visible-decoder-reply-is-the-full-measured-command-vector
                            (raw (s03-measured-paths *s03-packet-output-paths*
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-a-settings-reply-vector-asserts-the-seed-write-and-response-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p)
                                        (:e nth) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
