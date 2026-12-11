(in-package "SV")
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-saved-parser-fields-defined-p (saved)
  (let ((words (s03-saved-parser-and-counters saved)))
    (and (unsigned-byte-p 5 (nth 0 words))
         (unsigned-byte-p 8 (nth 1 words)) (unsigned-byte-p 8 (nth 2 words))
         (unsigned-byte-p 8 (nth 3 words)) (unsigned-byte-p 8 (nth 4 words))
         (unsigned-byte-p 14 (nth 5 words)) (<= (nth 5 words) 9359))))

(defthmd s03-a-sampled-reset-establishes-the-defined-parser-fields-and-deadline
  (s03-saved-parser-fields-defined-p
    (mv-nth 0 (s03-configured-source-edge prior (list 0 rx) common)))
  :hints (("Goal"
           :use (stories260k-fit03-a-sampled-reset-initializes-the-saved-packet-prefix-and-tape-counters)
           :in-theory (union-theories '(s03-saved-parser-fields-defined-p
                                        (:e unsigned-byte-p) (:e <) (:e nth) (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-parser-header-reads-the-projected-byte-prefix-and-length
  (let ((cut (s03-measured-paths *s03-packet-inputs* pre))
        (saved (s03-measured-paths *s03-parser-and-counter-paths* pre)))
    (and (equal (nth 3 cut) (nth 0 saved)) (equal (nth 4 cut) (nth 1 saved))
         (equal (nth 5 cut) (nth 2 saved)) (equal (nth 6 cut) (nth 3 saved))
         (equal (nth 7 cut) (nth 4 saved)) (equal (nth 9 cut) (nth 5 saved))
         (equal (nth 10 cut) (nth 6 saved))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-parser-header-reads-the-same-service-control-contacts
  (let ((cut (s03-measured-paths *s03-packet-inputs* pre)))
    (and (equal (nth 0 cut) (s260-pin "rst_n" pre))
         (equal (nth 2 cut) (s260-pin "sending" pre))
         (equal (nth 11 cut) (s260-pin "core_busy" pre))
         (equal (nth 12 cut) (s260-pin "sample_busy" pre))
         (equal (nth 13 cut) (s260-pin "done" pre))
         (equal (nth 14 cut) (s260-pin "winner" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-physical-header-test-uses-the-indexed-command-contacts
  (let ((cut (s03-measured-paths *s03-packet-inputs* pre)))
    (equal (s03-physical-packet-header-state-p pre partial wait length core sample done winner)
           (and (equal (nth 0 cut) 1) (equal (nth 2 cut) 0)
                (equal (nth 9 cut) wait) (equal (nth 10 cut) length)
                (equal (nth 11 cut) core) (equal (nth 12 cut) sample) (equal (nth 13 cut) done)
                (implies (equal done 1) (equal (nth 14 cut) winner))
                (s03-parser-prefix-matches-registers-p partial
                    (nth 3 cut) (nth 4 cut) (nth 5 cut) (nth 6 cut) (nth 7 cut))
                (unsigned-byte-p 5 (nth 3 cut))
                (unsigned-byte-p 8 (nth 4 cut)) (unsigned-byte-p 8 (nth 5 cut))
                (unsigned-byte-p 8 (nth 6 cut)) (unsigned-byte-p 8 (nth 7 cut))
                (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
                (bitp core) (bitp sample) (bitp done) (unsigned-byte-p 9 winner))))
  :hints (("Goal"
           :in-theory (e/d (s03-physical-packet-header-state-p s03-measured-paths nth)
                           (svex-env-lookup s03-parser-prefix-matches-registers-p))
           :cases ((equal done 1))
           :do-not-induct t))))

(defthmd s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-saved-parser-and-counters prior))
       (physical-wait (nth 5 saved))
       (partial (acl2::tp-get :partial reference))
       (length (len (acl2::tp-get :tape reference)))
       (ref-wait (acl2::tp-get :wait reference)))
    (implies (and (s03-service-command-state-matches-reference-p prior reference)
                  (s03-saved-parser-fields-defined-p prior)
                  (unsigned-byte-p 8 length)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "sending" pre) 0)
                  (equal (s260-pin "core_busy" pre) core-busy) (bitp core-busy)
                  (equal (s260-pin "sample_busy" pre) sample-busy) (bitp sample-busy)
                  (equal (s260-pin "done" pre) done) (bitp done)
                  (unsigned-byte-p 9 winner) (implies (equal done 1) (equal (s260-pin "winner" pre) winner))
                  (implies (equal (cadr partial) 3) (natp ref-wait)))
      (and (s03-physical-packet-header-state-p pre partial physical-wait length core-busy sample-busy done winner)
           (implies (equal (cadr partial) 3) (equal physical-wait ref-wait)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 (:instance s03-the-parser-header-reads-the-projected-byte-prefix-and-length
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-parser-header-reads-the-same-service-control-contacts
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-physical-header-test-uses-the-indexed-command-contacts
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (partial (acl2::tp-get :partial reference))
                            (wait (nth 5 (s03-saved-parser-and-counters prior)))
                            (length (len (acl2::tp-get :tape reference)))
                            (core core-busy) (sample sample-busy)))
           :in-theory (union-theories '(s03-configured-source-edge
                                        s03-service-command-state-matches-reference-p s03-saved-parser-matches-reference-p
                                        s03-saved-parser-fields-defined-p natp nfix (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
