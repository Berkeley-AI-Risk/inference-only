(in-package "SV")
(include-book "source-sampled-pre-head-derived-hold-headers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-physical-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-dirty"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd stories260k-fit03-the-related-command-and-arithmetic-state-refines-every-released-hold-prefix
  (b* (((list prior edge ghost sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       (common (s260-source-configuration))
       (last-age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
       (start (list 1 0 pc age i j k ell pos limit))
       (end (list 1 0 pc (+ age (len pins)) i j k ell pos limit))
       (next (s03-sampled-hold-frame-after-pins pins frame)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (s03-matched-sampled-hold-frame-p frame start tail marks idle)
                  (natp age) (<= 3 age) (<= (+ age (len pins)) last-age)
                  (acl2::tp-pins-p pins)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled))
      (and (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom sampled)
           (s03-released-uncancelled-core-pin-prefix-p pins prior common)
           (s03-before-head-each-core-clock-is-busy-p pins prior common)
           (s03-working-hold-command-frame-p next)
           (s03-matched-sampled-hold-frame-p next end tail marks idle)
           (implies (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*)
             (subsetp-equal (caddr (cddddr next)) acl2::*m5d-head-writes*)))))
  :hints (("Goal"
           :use (stories260k-fit03-released-working-pin-history-derives-each-hold-header-and-keeps-the-saved-command-state
                 stories260k-fit03-the-matched-hold-prefix-measures-physical-release-and-busy-on-each-actual-pin
                 stories260k-fit03-every-released-hold-prefix-matches-the-sampled-service-and-reaches-its-exact-age
                 stories260k-fit03-physical-arithmetic-pin-prefixes-preserve-the-numerical-cache-disagreement-bound)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
