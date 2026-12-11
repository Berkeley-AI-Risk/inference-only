(in-package "SV")
(include-book "source-sampled-reference-mass-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((env '(s03-source-edge-environment prior pins (s260-source-configuration)))
       (clock `(s03-work-edge ,env))
       (inputs `(s03-measured-paths *s03-sampler-service-paths* (mv-nth 1 ,clock))))
    `(defthmd stories260k-fit03-a-released-related-mass-lookup-saves-the-same-bounded-q30-word-in-both-models
       (b* ((row (acl2::tp-get :row sampled))
            (difference (acl2::tp-get :difference sampled))
            (saved (s03-service-sampler-state prior))
            (reference (mv-nth 0 (acl2::ts-cycle pins edge acl2::*s14-trained-rom* sampled)))
            (mass (acl2::tp-get :mass reference)))
         (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                       (equal (acl2::tp-get :phase sampled) :lookup)
                       (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                       (s03-source-isolated-sampler-controls-p ,inputs)
                       (equal (car saved) 3) (equal (nth 1 saved) row) (unsigned-byte-p 9 row)
                       (equal (nth 6 saved) difference) (unsigned-byte-p 40 difference))
           (and (equal (nth 10 (s03-service-sampler-state (mv-nth 0 ,clock))) mass)
                (natp mass) (<= mass #x40000000) (unsigned-byte-p 31 mass))))
       :hints (("Goal"
                :use (s03-the-reference-lookup-pin-saves-the-exact-bounded-mass-for-the-next-sum
                      (:instance stories260k-fit03-the-reference-exponential-lookup-including-the-cutoff-is-bounded-by-one-in-q30
                                 (difference (acl2::tp-get :difference sampled)))
                      (:instance s03-observed-sampler-mass-lookup-matches-the-reference-at-the-saved-difference
                                 (reference sampled)
                                 (seed (nth 3 ,inputs)) (index (nth 5 ,inputs)) (payload (nth 6 ,inputs))))
                :in-theory (union-theories '(s03-source-isolated-sampler-controls-p (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
