(in-package "SV")
(include-book "source-sampled-step-launch-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-step-launch-positions"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-step-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-reference-sampled-plan-uses-the-naturalized-cache-index
  (equal (acl2::ts-core-plan (nfix cached) tape) (acl2::ts-core-plan cached tape))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-core-plan) (acl2::tp-plan butlast))))))

(local (defthmd s03-a-nonempty-reference-step-tape-has-positive-length
  (implies (consp tape) (< 0 (len tape)))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-an-accepted-physical-step-enters-the-memory-invariant-with-the-actual-reference-successor
  (b* ((common (s260-source-configuration))
       ((mv next & &) (s03-trained-work-edge prior pins))
       ((mv & configured &) (s03-configured-source-edge prior pins common))
       ((mv started & &) (acl2::ts-cycle pins edge rom idle))
       (tape (acl2::tp-get :tape idle))
       (cached (nfix (acl2::tp-get :cached idle)))
       (partial (acl2::tp-get :partial idle))
       (greedy (acl2::m5d-start-engine (acl2::tp-plan cached (- (len tape) cached)) edge started))
       (tail (acl2::s03-reference-greedy-tail cached tape))
       (shadow (acl2::m5d-prefix-ram rom (take cached tape))))
    (implies (and (equal (car pins) 1)
                  (s03-service-command-state-matches-reference-p prior idle)
                  (not (acl2::tp-get :tx idle)) (not (acl2::tp-get :plan idle)) (not (acl2::tp-get :phase idle))
                  (acl2::s03-sampled-reference-receives-step-p idle)
                  (acl2::m5d-idle-numerical-p idle rom)
                  (acl2::s03-sampled-tape-has-an-uncached-suffix-p idle)
                  (consp tape) (<= (len tape) 128)
                  (s03-idle-cache-matches-reference-p cached prior (acl2::tp-get :ram idle))
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-physical-packet-header-state-p configured partial physical-wait (len tape) 0 0 0 winner)
                  (implies (equal (cadr partial) 3) (equal physical-wait (acl2::tp-get :wait idle))))
      (s03-sampled-pre-head-memory-matches-p next rom started greedy tail shadow acl2::*m5d-head-writes* nil)))
  :hints (("Goal"
           :use ((:instance s03-the-released-source-step-request-launches-the-idle-core-without-a-reply
                            (common (s260-source-configuration)) (sampled idle)
                            (length (len (acl2::tp-get :tape idle))))
                 (:instance s03-a-nonempty-reference-step-tape-has-positive-length
                            (tape (acl2::tp-get :tape idle)))
                 (:instance s03-the-physical-step-launch-positions-are-the-nonempty-uncached-reference-suffix
                            (common (s260-source-configuration)) (reference idle))
                 (:instance acl2::s03-the-actual-reference-step-successor-is-the-started-engine-with-its-original-tape-and-cache
                            (acl2::sampled idle) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance stories260k-fit03-an-accepted-warm-or-cold-step-establishes-the-sampled-pre-head-memory-invariant
                            (pin pins) (owner edge) (idle (mv-nth 0 (acl2::ts-cycle pins edge rom idle)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-service-command-state-matches-reference-p
                                        s03-the-reference-sampled-plan-uses-the-naturalized-cache-index
                                        (:e equal) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
