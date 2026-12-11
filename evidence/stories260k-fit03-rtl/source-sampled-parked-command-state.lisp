(in-package "SV")
(include-book "source-sampled-reset-parked-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; After completion the reference retains its last request number. The
; observer releases live ownership and may represent an empty observation
; as either NIL or a pair of empty fields.
(defund s03-sampled-parked-command-state-p (saved ghost reference cursor)
  (let ((sampler (s03-service-sampler-state saved)))
    (and (not (car ghost)) (not (cadr ghost))
         (not (acl2::tp-get :plan reference))
         (not (acl2::tp-get :phase reference))
         (s03-physical-core-engines-are-parked-p saved)
         (s03-typed-sampler-registers-p sampler)
         (equal (car sampler) 0)
         (s03-service-command-state-matches-reference-p saved reference)
         (s03-saved-parser-fields-defined-p saved)
         (s03-seed-word-tuple-defined-p (s03-saved-seed-and-generator saved))
         (s03-saved-transmit-state-matches-reference-p saved cursor (acl2::tp-get :tx reference)))))

(local (defthmd s03-the-full-reset-invariant-supplies-the-parked-command-state
  (implies (s03-sampled-parked-service-matches-p saved ghost reference cursor rom)
    (s03-sampled-parked-command-state-p saved ghost reference cursor))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-parked-service-matches-p s03-sampled-parked-command-state-p
                                        (:e car) (:e cdr) (:e not))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-an-asserted-reset-matches-the-record-and-establishes-the-parked-command-state
  (b* (((mv next record next-ghost) (s03-observe-sampled-source-edge prior (list 0 rx) edge ghost))
       ((mv reference-next effects commit) (acl2::ts-cycle (list 0 rx) edge rom reference)))
    (and (s03-sampled-clock-record-agrees-p rom record reference-next effects commit)
         (s03-sampled-parked-command-state-p next next-ghost reference-next nil)))
  :hints (("Goal"
           :use (stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
                 (:instance s03-the-full-reset-invariant-supplies-the-parked-command-state
                            (saved (mv-nth 0 (s03-observe-sampled-source-edge prior (list 0 rx) edge ghost)))
                            (ghost (mv-nth 2 (s03-observe-sampled-source-edge prior (list 0 rx) edge ghost)))
                            (reference (mv-nth 0 (acl2::ts-cycle (list 0 rx) edge rom reference)))
                            (cursor nil)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
