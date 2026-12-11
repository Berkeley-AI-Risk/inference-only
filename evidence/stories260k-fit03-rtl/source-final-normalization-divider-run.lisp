(in-package "SV")
(include-book "source-pre-head-divider-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-division-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-mathematical-divider-age-zero-state-is-its-typed-idle-input
  (equal (s14-div-slot-state 0 x d cold) cold)
  :hints (("Goal" :in-theory (enable s14-div-slot-state)))))

(defthm stories260k-fit03-the-complete-released-final-divider-prefix-drives-the-fresh-saturation-operand
  (b* ((rom (acl2::stories260k-fixed-rom))
       (tx (acl2::s03-reference-final-normalization-division lane rom tape))
       (x (loghead 64 (cadar (cadr tx))))
       (d (cadadr (cadr tx)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
       (before-retire (s03-service-state-after-pins divider-pins prior common))
       ((mv after-division division &) (s03-work-edge (s03-source-edge-environment before-retire division-pin common)))
       ((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment after-division fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (argument (acl2::s03-reference-final-normalization-divided-word lane rom tape)))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64)
                  (acl2::m5dp-token-list-p tape)
                  (equal (len divider-pins) 127)
                  (s03-released-divider-slot-prefix-p divider-pins prior common 0 x d)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (equal (s03-iterative-engine-saved :divider prior) cold)
                  (equal (car division-pin) 1) (equal (s03-head-contact "op" division) 9)
                  (equal (s03-head-contact "pc" division) 96) (equal (s03-head-contact "store" division) 1)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) '(97 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(97 1 1))
                  (equal (s03-head-contact "pc" issue) 97))
      (and (signed-byte-p 64 argument)
           (equal (s03-head-contact "arg0" issue) (loghead 64 argument)))))
  :hints (("Goal"
           :use ((:instance s03-the-mathematical-divider-age-zero-state-is-its-typed-idle-input
                            (cold (s14-div-cold iter neg zero divisor shift q remn value fault))
                            (x (loghead 64 (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                        lane (acl2::stories260k-fixed-rom) tape)))))
                            (d (cadadr (cadr (acl2::s03-reference-final-normalization-division
                                             lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance stories260k-fit03-the-actual-divider-registers-follow-the-mathematical-slot-through-any-released-prefix
                            (pins divider-pins) (age 0)
                            (numerator (loghead 64 (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                                lane (acl2::stories260k-fixed-rom) tape)))))
                            (denominator (cadadr (cadr (acl2::s03-reference-final-normalization-division
                                                       lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance stories260k-fit03-final-divider-retirement-and-two-source-fetch-clocks-feed-the-fresh-saturation-operand
                            (prior (s03-service-state-after-pins divider-pins prior common))
                            (saved-iteration iter) (saved-negative neg) (saved-zero zero) (saved-divisor divisor)
                            (saved-shift shift) (saved-quotient q) (saved-remainder remn)
                            (saved-value value) (saved-fault fault)))
           :in-theory (union-theories '((:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
