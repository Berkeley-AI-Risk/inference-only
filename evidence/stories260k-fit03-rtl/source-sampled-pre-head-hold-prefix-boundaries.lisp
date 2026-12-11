(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix
  (b* (((list source edge ghost reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((list expected-source expected-edge expected-ghost expected-reference)
        (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))
       ((list actual-source actual-edge actual-ghost actual-reference)
        (s03-sampled-hold-frame-after-pins pins frame)))
    (and (equal actual-source expected-source) (equal actual-edge expected-edge)
         (equal actual-ghost expected-ghost) (equal actual-reference expected-reference)))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (e/d (s03-sampled-hold-frame-after-pins s03-source-and-reference-state-after-clocks
                            s03-the-first-four-hold-frame-fields-are-the-paired-observer-step)
                           (s03-sampled-hold-frame-step s03-observe-sampled-source-edge acl2::ts-cycle)))))

(local (defthm s03-the-paired-reference-state-is-the-fourth-field
  (equal (nth 3 paired) (cadddr paired))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
  (b* (((list source edge & reference) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((list actual-source & & actual-reference) (s03-sampled-hold-frame-after-pins pins frame)))
    (and (equal actual-source (s03-service-state-after-pins pins source (s260-source-configuration)))
         (implies (natp edge)
           (equal actual-reference (acl2::s03-sampled-reference-after-pins pins edge rom reference)))))
  :hints (("Goal"
           :use (s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix
                 (:instance s03-the-source-terminal-state-of-an-observed-pin-prefix-is-the-actual-configured-state
                            (source (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (reference (cadddr frame))
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reference-terminal-state-of-an-observed-pin-prefix-is-the-actual-service-state
                            (source (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (reference (cadddr frame))
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-the-paired-reference-state-is-the-fourth-field (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
