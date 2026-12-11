(in-package "SV")
(include-book "source-sampled-settings-payload-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-bus-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-a-complete-typed-settings-header-carries-all-sixteen-payload-bytes
  (let* ((partial (acl2::tp-get :partial sampled))
         (bytes (s03-settings-bytes-of-partial-packet partial)))
    (implies (and (s03-reference-accepts-settings-p sampled) (s03-settings-byte-list-p partial))
      (and (equal bytes (nthcdr 3 partial))
           (s03-settings-byte-list-p bytes) (equal (len bytes) 16))))
  :hints (("Goal"
           :in-theory (enable s03-reference-accepts-settings-p s03-settings-bytes-of-partial-packet
                              s03-settings-byte-list-p nthcdr acl2::len-of-nthcdr)
           :do-not-induct t))))

(local (defthmd s03-the-work-clock-pending-seed-is-the-saved-physical-settings-register
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (equal (s260-pin "pending_seed" pre) (s03-pending-settings-word prior)))
  :hints (("Goal"
           :use (s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("pending_seed")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                        (:e s03-known-measured-paths-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-reference-packing-of-the-settings-bytes-is-an-integer
  (integerp (acl2::ts-seed-bytes bytes))
  :hints (("Goal"
           :induct (acl2::ts-seed-bytes bytes)
           :in-theory (enable acl2::ts-seed-bytes)))))

(defthmd s03-the-accepted-settings-checksum-reads-the-exact-sixteen-byte-reference-seed
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (partial (acl2::tp-get :partial sampled))
       (bytes (s03-settings-bytes-of-partial-packet partial))
       (seed (acl2::ts-seed-bytes (nthcdr 3 partial))))
    (implies (and (s03-reference-accepts-settings-p sampled)
                  (s03-settings-byte-list-p partial)
                  (s03-pending-seed-carries-settings-bytes-p bytes (s03-pending-settings-word prior)))
      (and (equal (s260-pin "pending_seed" pre) seed)
           (unsigned-byte-p 128 seed))))
  :hints (("Goal"
           :use (s03-a-complete-typed-settings-header-carries-all-sixteen-payload-bytes
                 s03-the-work-clock-pending-seed-is-the-saved-physical-settings-register
                 (:instance s03-sixteen-settings-bytes-determine-the-related-physical-pending-seed
                            (bytes (s03-settings-bytes-of-partial-packet (acl2::tp-get :partial sampled)))
                            (word (s03-pending-settings-word prior)))
                 (:instance s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-reference-packing-of-the-settings-bytes-is-an-integer
                            (bytes (nthcdr 3 (acl2::tp-get :partial sampled)))))
           :in-theory (union-theories '(4vec->upper) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
