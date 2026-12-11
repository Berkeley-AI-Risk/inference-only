(in-package "SV")
(include-book "source-sampled-reset-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-reset-pin-starts-a-new-matching-history-from-its-actual-saved-successor
  (let* ((pin (list 0 rx))
         (next (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))))
    (equal (s03-source-and-reference-clocks-agree-p (cons pin after) prior edge ghost rom reference)
           (s03-source-and-reference-clocks-agree-p after next (1+ (nfix edge)) nil rom (acl2::ts-reset))))
  :hints (("Goal"
           :use (stories260k-fit03-an-asserted-source-reset-matches-the-reference-record-and-establishes-idle-state)
           :in-theory (union-theories '(s03-source-and-reference-clocks-agree-p endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-clock-agreement-composes-through-a-reset-from-any-prior-working-state
  (b* (((list reset-prior reset-edge reset-ghost &)
        (s03-source-and-reference-state-after-clocks before prior edge ghost rom reference))
       (pin (list 0 rx))
       ((mv reset-next & &) (s03-observe-sampled-source-edge reset-prior pin reset-edge reset-ghost)))
    (equal (s03-source-and-reference-clocks-agree-p (append before (cons pin after)) prior edge ghost rom reference)
           (and (s03-source-and-reference-clocks-agree-p before prior edge ghost rom reference)
                (s03-source-and-reference-clocks-agree-p after
                  reset-next (1+ (nfix reset-edge)) nil rom (acl2::ts-reset)))))
  :hints (("Goal"
           :use ((:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                            (prefix before) (suffix (cons (list 0 rx) after)) (source prior))
                 (:instance s03-a-reset-pin-starts-a-new-matching-history-from-its-actual-saved-successor
                            (prior (car (s03-source-and-reference-state-after-clocks before prior edge ghost rom reference)))
                            (edge (cadr (s03-source-and-reference-state-after-clocks before prior edge ghost rom reference)))
                            (ghost (caddr (s03-source-and-reference-state-after-clocks before prior edge ghost rom reference)))
                            (reference (cadddr (s03-source-and-reference-state-after-clocks before prior edge ghost rom reference)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
