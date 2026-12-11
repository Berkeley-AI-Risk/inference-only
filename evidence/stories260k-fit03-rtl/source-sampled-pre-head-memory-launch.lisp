(in-package "SV")
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scratch-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-launch-and-park"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-an-accepted-warm-or-cold-step-establishes-the-sampled-pre-head-memory-invariant
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (tape (acl2::tp-get :tape idle))
       (start (nfix (acl2::tp-get :cached idle)))
       (end (1- (len tape)))
       (sampled (acl2::m5d-start-engine (acl2::ts-core-plan start tape) owner idle))
       (greedy (acl2::m5d-start-engine (acl2::tp-plan start (- (len tape) start)) owner idle))
       (tail (acl2::s03-reference-greedy-tail start tape))
       (shadow (acl2::m5d-prefix-ram rom (take start tape))))
    (implies (and (acl2::m5d-idle-numerical-p idle rom)
                  (s03-idle-cache-matches-reference-p start prior (acl2::tp-get :ram idle))
                  (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end)
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-head-contact "first_pos" pre) start)
                  (equal (s03-head-contact "last_pos" pre) end))
      (s03-sampled-pre-head-memory-matches-p next rom sampled greedy tail shadow acl2::*m5d-head-writes* nil)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-an-accepted-source-step-enters-the-aligned-sampled-scratch-invariant
                            (pins pin) (common (s260-source-configuration)))
                 stories260k-fit03-an-accepted-warm-or-cold-source-step-begins-with-matching-required-cache-bits)
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
