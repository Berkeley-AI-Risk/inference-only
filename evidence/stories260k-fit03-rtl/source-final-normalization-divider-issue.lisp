(in-package "SV")
(include-book "source-final-normalization-divider-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-division-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-encoded-numerator-and-the-positive-signed-denominator-fit-their-issue-buses
  (implies (and (signed-byte-p 64 numerator) (signed-byte-p 48 denominator) (posp denominator))
    (and (unsigned-byte-p 64 (loghead 64 numerator))
         (unsigned-byte-p 48 denominator)
         (equal (4vec-concat 64 (loghead 64 numerator) 0) (loghead 64 numerator))
         (equal (4vec-concat 64 denominator 0) denominator)
         (equal (4vec-concat 64 (4vec-sign-ext 48 denominator) 0) denominator)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p signed-byte-p posp integer-range-p
                                     4vec-sign-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                                     bitops::loghead-identity acl2::logext-identity)))))

(defthm stories260k-fit03-two-final-divider-fetch-clocks-deliver-the-encoded-reference-operands-from-the-saved-scalars
  (b* ((rom (acl2::stories260k-fixed-rom))
       (tx (acl2::s03-reference-final-normalization-division lane rom tape))
       (numerator (cadar (cadr tx)))
       (denominator (cadadr (cadr tx)))
       ((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common))))
    (implies (and (consp tape) (<= (len tape) 128) (natp lane) (< lane 64) (acl2::m5dp-token-list-p tape)
                  (equal (nth 2 (s03-saved-scalar-words t prior)) denominator)
                  (equal (nth 3 (s03-saved-scalar-words t prior)) (loghead 64 numerator))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) '(96 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(96 1 1))
                  (equal (s03-head-contact "pc" issue) 96))
      (and (equal (s03-head-contact "arg0" issue) (loghead 64 numerator))
           (equal (s03-head-contact "arg1" issue) denominator)
           (equal (4vec-concat 64 (s03-head-contact "arg0" issue) 0) (loghead 64 numerator))
           (equal (4vec-concat 64 (s03-head-contact "arg1" issue) 0) denominator))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-final-normalization-divider-operands-and-result-fit-the-actual-scalar-lanes
                            (acl2::lane lane) (acl2::tape tape))
                 (:instance s03-the-encoded-numerator-and-the-positive-signed-denominator-fit-their-issue-buses
                            (numerator (cadar (cadr (acl2::s03-reference-final-normalization-division
                                                     lane (acl2::stories260k-fixed-rom) tape))))
                            (denominator (cadadr (cadr (acl2::s03-reference-final-normalization-division
                                                        lane (acl2::stories260k-fixed-rom) tape)))))
                 (:instance stories260k-fit03-the-final-divider-fetch-captures-the-saved-numerator-and-divisor-and-subsequent-clocks-hold-them
                            (pins fetch-pin) (age 0))
                 (:instance stories260k-fit03-the-final-divider-fetch-captures-the-saved-numerator-and-divisor-and-subsequent-clocks-hold-them
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin) (age 1))
                 (:instance stories260k-fit03-the-final-divider-issue-ports-read-the-physical-captured-numerator-and-divisor
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common))))
                            (pins issue-pin)))
           :in-theory (union-theories '((:e equal) (:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
