(in-package "SV")
(include-book "source-sampled-active-reference-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-read-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-saved-sampler-read-clock-uses-the-actual-row-array-register
  (equal (nth 4 saved) (car (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthm stories260k-fit03-the-actual-sampler-read-clock-emits-the-reference-pin-clock-event
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pins common))
       ((mv & pre post) (s03-work-edge env))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (saved (s03-service-sampler-state prior))
       (phase (car saved)) (row (nth 1 saved)) (packed (nth 4 saved))
       (value (acl2::ts-row row sampled)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial wait length core-busy sampler-busy done winner)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (member-equal phase '(1 8)) (unsigned-byte-p 9 row)
                  (equal (acl2::tp-get :phase sampled) (if (equal phase 1) :read-score :read-mass))
                  (equal (acl2::tp-get :row sampled) row)
                  (if (equal phase 1) (signed-byte-p 40 value) (unsigned-byte-p 40 value))
                  (s03-packed-sampler-rows-match-reference-p packed sampled))
      (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled))
             (mv-nth 1 (acl2::ts-cycle pins edge rom sampled)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-reference-sampling-without-clear-keeps-the-physical-core-parked-and-the-sampler-input-writes-disabled
                            (common (s260-source-configuration)))
                 (:instance s03-packed-sampler-rows-match-reference-p-necc
                            (probe (nth 1 (s03-service-sampler-state prior)))
                            (packed (nth 4 (s03-service-sampler-state prior))))
                 (:instance stories260k-fit03-the-released-physical-sampler-read-effect-is-the-reference-read-at-the-same-row
                            (reference sampled)
                            (seed (nth 3 (s03-measured-paths *s03-sampler-service-paths*
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (index (nth 5 (s03-measured-paths *s03-sampler-service-paths*
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (score (nth 6 (s03-measured-paths *s03-sampler-service-paths*
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))))
                 (:instance acl2::s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                            (acl2::s sampled) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom)))
           :cases ((equal (car (s03-service-sampler-state prior)) 1))
           :in-theory (union-theories '(s03-source-isolated-sampler-controls-p
                                        s03-saved-sampler-read-clock-uses-the-actual-row-array-register
                                        member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
