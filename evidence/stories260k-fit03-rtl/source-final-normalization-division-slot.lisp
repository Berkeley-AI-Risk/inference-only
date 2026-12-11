(in-package "SV")
(include-book "source-final-normalization-divider-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-division-to-saturation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-alu-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-final-saturation-reference-operand-fits-the-signed-64-bit-issue-port
  (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64)
                (acl2::m5dp-token-list-p tape))
    (signed-byte-p 64
      (acl2::s03-reference-final-normalization-divided-word lane (acl2::stories260k-fixed-rom) tape)))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
                            (acl2::tape tape) (acl2::lane lane))
                 (:instance acl2::stories260k-fit03-the-final-normalization-division-retirement-supplies-the-next-saturation-argument
                            (acl2::tape tape) (acl2::lane lane) (acl2::rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-final-divider-retirement-and-two-source-fetch-clocks-feed-the-fresh-saturation-operand
  (b* (((mv after-division division &) (s03-work-edge (s03-source-edge-environment prior division-pin common)))
       ((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment after-division fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (rom (acl2::stories260k-fixed-rom))
       (tx (acl2::s03-reference-final-normalization-division lane rom tape))
       (numerator (loghead 64 (cadar (cadr tx))))
       (divisor (cadadr (cadr tx)))
       (cold (s14-div-cold saved-iteration saved-negative saved-zero saved-divisor saved-shift saved-quotient
                          saved-remainder saved-value saved-fault)))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64)
                  (acl2::m5dp-token-list-p tape)
                  (equal (car division-pin) 1) (equal (s03-head-contact "op" division) 9)
                  (equal (s03-head-contact "pc" division) 96) (equal (s03-head-contact "store" division) 1)
                  (s14-div-idle-inputsp saved-iteration saved-negative saved-zero saved-divisor saved-shift
                                       saved-quotient saved-remainder saved-value saved-fault numerator divisor)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state 127 numerator divisor cold))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) '(97 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(97 1 1))
                  (equal (s03-head-contact "pc" issue) 97))
      (and (signed-byte-p 64 (acl2::s03-reference-final-normalization-divided-word lane rom tape))
           (equal (s03-head-contact "arg0" issue)
                  (loghead 64 (acl2::s03-reference-final-normalization-divided-word lane rom tape))))))
  :hints (("Goal"
           :use (s03-the-final-saturation-reference-operand-fits-the-signed-64-bit-issue-port
                 (:instance stories260k-fit03-a-final-normalization-divider-that-accepted-the-reference-operands-retires-the-reference-word
                            (pins division-pin) (iter saved-iteration) (neg saved-negative) (zero saved-zero)
                            (divisor saved-divisor) (shift saved-shift) (q saved-quotient) (remn saved-remainder)
                            (value saved-value) (fault saved-fault))
                 (:instance stories260k-fit03-a-final-division-retiring-its-reference-word-feeds-the-exact-saturation-argument
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s14-div-idle-inputsp) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
