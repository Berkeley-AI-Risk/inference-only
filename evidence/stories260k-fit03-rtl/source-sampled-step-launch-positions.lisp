(in-package "SV")
(include-book "source-sampled-reset-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-launch-positions"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-uncached-suffix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-parser-and-tape-fields-are-a-checked-projection-of-the-saved-machine
  (s03-contact-saved-state-check-p *s03-parser-and-counter-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-launch-position-inputs-are-the-parser-cache-and-tape-counts
  (equal (s03-measured-paths *s03-launch-position-inputs* pre)
         (list (nth 7 (s03-measured-paths *s03-parser-and-counter-paths* pre))
               (nth 6 (s03-measured-paths *s03-parser-and-counter-paths* pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths nth) (svex-env-lookup))
           :do-not-induct t))))

(defthmd s03-the-measured-step-consumes-the-cache-and-length-of-the-related-saved-command-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env)))
    (implies (s03-service-command-state-matches-reference-p prior reference)
      (equal (s03-measured-paths *s03-launch-position-inputs* pre)
             (list (nfix (acl2::tp-get :cached reference)) (len (acl2::tp-get :tape reference))))))
  :hints (("Goal"
           :use (s03-parser-and-tape-fields-are-a-checked-projection-of-the-saved-machine
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-parser-and-counter-paths*))
                 (:instance s03-the-measured-launch-position-inputs-are-the-parser-cache-and-tape-counts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-service-command-state-matches-reference-p
                                        s03-saved-parser-and-counters car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-nonempty-uncached-suffix-fits-the-seven-bit-start-and-initial-limit
  (b* ((tape (acl2::tp-get :tape reference))
       (start (nfix (acl2::tp-get :cached reference)))
       (end (1- (len tape))))
    (implies (and (consp tape) (<= (len tape) 128)
                  (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference))
      (and (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end)
           (unsigned-byte-p 8 (len tape)) (< 0 (len tape)))))
  :hints (("Goal"
           :in-theory (enable acl2::s03-sampled-tape-has-an-uncached-suffix-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-two-launch-position-measurements-are-the-actual-core-ports
  (implies (equal (s03-measured-paths *s03-launch-position-outputs* pre) (list start end))
    (and (equal (s03-head-contact "first_pos" pre) start)
         (equal (s03-head-contact "last_pos" pre) end)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact cons-equal car-cons cdr-cons)
                           (svex-env-lookup))))))

(defthmd s03-the-physical-step-launch-positions-are-the-nonempty-uncached-reference-suffix
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (tape (acl2::tp-get :tape reference))
       (start (nfix (acl2::tp-get :cached reference)))
       (end (1- (len tape))))
    (implies (and (s03-service-command-state-matches-reference-p prior reference)
                  (acl2::s03-sampled-tape-has-an-uncached-suffix-p reference)
                  (consp tape) (<= (len tape) 128))
      (and (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end)
           (equal (s03-head-contact "first_pos" pre) start)
           (equal (s03-head-contact "last_pos" pre) end))))
  :hints (("Goal"
           :use (s03-a-nonempty-uncached-suffix-fits-the-seven-bit-start-and-initial-limit
                 s03-the-measured-step-consumes-the-cache-and-length-of-the-related-saved-command-state
                 (:instance s03-physical-launch-positions-read-the-cached-prefix-and-the-last-occupied-tape-position
                            (env (s03-source-edge-environment prior pins common))
                            (cached (nfix (acl2::tp-get :cached reference)))
                            (length (len (acl2::tp-get :tape reference))))
                 (:instance s03-the-two-launch-position-measurements-are-the-actual-core-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (start (nfix (acl2::tp-get :cached reference)))
                            (end (1- (len (acl2::tp-get :tape reference))))))
           :in-theory (union-theories '(len (:e unary--) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
