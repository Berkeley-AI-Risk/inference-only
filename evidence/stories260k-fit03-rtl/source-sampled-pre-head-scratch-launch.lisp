(in-package "SV")
(include-book "source-pre-head-reference-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-scratch-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-accepted-source-cursor-bounds-the-cached-start-and-sampled-plan-length
  (implies (and (unsigned-byte-p 7 start) (unsigned-byte-p 7 (1- length))
                (<= start (1- length)))
    (and (natp start) (< start length) (<= length 128)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(defthm stories260k-fit03-an-accepted-source-step-enters-the-aligned-sampled-scratch-invariant
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (tape (acl2::tp-get :tape idle))
       (start (nfix (acl2::tp-get :cached idle)))
       (end (1- (len tape)))
       (sampled (acl2::m5d-start-engine (acl2::ts-core-plan start tape) owner idle))
       (greedy (acl2::m5d-start-engine (acl2::tp-plan start (- (len tape) start)) owner idle))
       (tail (acl2::s03-reference-greedy-tail start tape))
       (shadow (acl2::m5d-prefix-ram rom (take start tape))))
    (implies (and (acl2::m5d-idle-numerical-p idle rom)
                  (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end)
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-head-contact "first_pos" pre) start)
                  (equal (s03-head-contact "last_pos" pre) end))
      (and (s03-sampled-source-cursor-aligned-p next rom sampled greedy tail shadow acl2::*m5d-head-writes*)
           (acl2::s03-scratch-state-ready-p sampled nil)
           (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
           (s03-marked-ordinary-banks-agree-p next (acl2::tp-get :ram sampled) nil))))
  :hints (("Goal"
           :use (stories260k-fit03-an-accepted-source-launch-aligns-the-physical-working-cursor-with-the-sampled-reference
                 (:instance s03-the-accepted-source-cursor-bounds-the-cached-start-and-sampled-plan-length
                            (start (nfix (acl2::tp-get :cached idle))) (length (len (acl2::tp-get :tape idle))))
                 (:instance acl2::stories260k-fit03-an-accepted-sampled-launch-initializes-scratch-readiness-and-the-transaction-clock
                            (acl2::start (nfix (acl2::tp-get :cached idle))) (acl2::tape (acl2::tp-get :tape idle))
                            (acl2::owner owner) (acl2::rom rom) (acl2::engine idle))
                 (:instance stories260k-fit03-starting-a-reference-plan-with-no-marks-allows-arbitrary-old-ordinary-scratch-contents
                            (saved (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (ram (acl2::tp-get :ram (acl2::m5d-start-engine
                                    (acl2::ts-core-plan (nfix (acl2::tp-get :cached idle)) (acl2::tp-get :tape idle)) owner idle)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
