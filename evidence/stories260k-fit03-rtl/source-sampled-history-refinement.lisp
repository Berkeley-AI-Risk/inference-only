(in-package "SV")
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; Match exactly the public fit03 predicate on a single edge so the source
; state invariant can be proved by induction over the actual pin history.
(defund s03-sampled-clock-record-agrees-p (rom record reference-next reference-events reference-commit)
  (and (true-listp record) (equal (len record) 2)
       (equal (car record) (list (cons :uart-tx (acl2::tp-tx-pin (acl2::tp-get :tx reference-next)))))
       (acl2::tp-v2-effects-okp reference-events (cadr record))
       (or (not reference-commit)
           (equal (acl2::ts-fresh-sample rom (car reference-commit) (cadr reference-commit))
                  (cddr reference-commit)))))

(defun s03-source-and-reference-clocks-agree-p (history prior edge ghost rom reference)
  (if (endp history) t
    (b* (((mv next record ghost-next) (s03-observe-sampled-source-edge prior (car history) edge ghost))
         ((mv reference-next reference-events reference-commit) (acl2::ts-cycle (car history) edge rom reference)))
      (and (s03-sampled-clock-record-agrees-p rom record reference-next reference-events reference-commit)
           (s03-source-and-reference-clocks-agree-p (cdr history) next (1+ (nfix edge))
                                                   ghost-next rom reference-next)))))

(defthmd s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
  (implies (natp edge)
    (equal (acl2::ts-matches history (s03-observed-sampled-source-trace history prior edge ghost) edge rom reference)
           (s03-source-and-reference-clocks-agree-p history prior edge ghost rom reference)))
  :hints (("Goal" :induct (s03-source-and-reference-clocks-agree-p history prior edge ghost rom reference)
           :in-theory (e/d (s03-source-and-reference-clocks-agree-p s03-observed-sampled-source-trace
                            s03-sampled-clock-record-agrees-p acl2::ts-matches)
                           (s03-observe-sampled-source-edge acl2::ts-cycle acl2::ts-fresh-sample
                            acl2::tp-v2-effects-okp acl2::tp-tx-pin acl2::tp-get)))))
