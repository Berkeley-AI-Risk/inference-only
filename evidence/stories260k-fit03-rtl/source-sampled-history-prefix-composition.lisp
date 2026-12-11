(in-package "SV")
(include-book "source-sampled-history-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-source-and-reference-state-after-clocks (pins source edge ghost rom reference)
  (if (endp pins)
      (list source edge ghost reference)
    (b* (((mv next & ghost-next) (s03-observe-sampled-source-edge source (car pins) edge ghost))
         ((mv reference-next & &) (acl2::ts-cycle (car pins) edge rom reference)))
      (s03-source-and-reference-state-after-clocks (cdr pins) next (1+ (nfix edge))
                                                    ghost-next rom reference-next))))

(defthmd s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
  (b* (((list next edge-next ghost-next reference-next)
         (s03-source-and-reference-state-after-clocks prefix source edge ghost rom reference)))
    (equal (s03-source-and-reference-clocks-agree-p (append prefix suffix) source edge ghost rom reference)
           (and (s03-source-and-reference-clocks-agree-p prefix source edge ghost rom reference)
                (s03-source-and-reference-clocks-agree-p suffix next edge-next ghost-next rom reference-next))))
  :hints (("Goal"
           :induct (s03-source-and-reference-state-after-clocks prefix source edge ghost rom reference)
           :in-theory (e/d (s03-source-and-reference-state-after-clocks s03-source-and-reference-clocks-agree-p
                            binary-append)
                           (s03-observe-sampled-source-edge acl2::ts-cycle s03-sampled-clock-record-agrees-p)))))

(defthmd s03-a-matching-clock-prefix-also-matches-the-public-service-predicate-on-that-prefix
  (implies (and (natp edge)
                (s03-source-and-reference-clocks-agree-p (append prefix suffix) source edge ghost rom reference))
    (acl2::ts-matches prefix (s03-observed-sampled-source-trace prefix source edge ghost) edge rom reference))
  :hints (("Goal"
           :use (s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                 (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                            (history prefix) (prior source)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
