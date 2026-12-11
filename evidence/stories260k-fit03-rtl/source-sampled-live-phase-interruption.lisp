(in-package "SV")
(include-book "source-sampled-pre-head-interrupted-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-interruption-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-a-pin-list-with-two-contacts-is-determined-by-its-first-two-entries
  (implies (and (true-listp pin) (equal (len pin) 2))
    (equal (list (car pin) (cadr pin)) pin))
  :hints (("Goal" :cases ((consp pin)) :in-theory (enable true-listp len))
          ("Subgoal 1" :cases ((consp (cdr pin)) (consp (cddr pin)))))
  :rule-classes nil))

(local (defthmd s03-a-binary-asserted-reset-pin-reconstructs-its-two-contacts
  (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
    (equal (list 0 (cadr pin)) pin))
  :hints (("Goal" :use s03-a-pin-list-with-two-contacts-is-determined-by-its-first-two-entries
           :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(local (defthmd s03-the-reference-commit-field-is-empty-on-an-asserted-reset-pin
  (implies (equal (car pin) 0)
    (not (mv-nth 2 (acl2::ts-cycle pin edge rom reference))))
  :hints (("Goal" :in-theory (enable acl2::ts-cycle) :do-not-induct t))))

(defthmd s03-a-live-head-or-active-sampler-state-supplies-the-general-clear-entry
  (implies (or (s03-related-live-head-observer-state-p prior pos ghost reference cursor)
               (s03-active-sampler-command-history-state-p prior edge reference cursor))
    (s03-related-active-clear-entry-p prior reference cursor))
  :hints (("Goal"
           :use s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
           :in-theory (union-theories '(s03-related-live-head-observer-state-p s03-head-command-state-p
                                        s03-active-sampler-command-history-state-p
                                        s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                        s03-related-active-clear-entry-p
                                        s03-synchronized-head-clocks-p s03-head-live-cursor-p
                                        car-cons cdr-cons member-equal (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-a-binary-reset-or-related-clear-matches-and-enters-the-parked-boundary
  (b* (((list source edge ghost reference & & & tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom)))
    (implies (and (acl2::tp-pins-p (list pin))
                  (or (equal (car pin) 0)
                      (and (s03-related-active-clear-entry-p source reference tx-cursor)
                           (acl2::s03-sampled-reference-receives-clear-p reference))))
      (and (s03-source-and-reference-clocks-agree-p (list pin) source edge ghost rom reference)
           (s03-matched-pre-head-interruption-successor-p frame pin))))
  :hints (("Goal"
           :cases ((equal (car pin) 0))
           :use (s03-a-binary-asserted-reset-pin-reconstructs-its-two-contacts
                 (:instance s03-the-reference-commit-field-is-empty-on-an-asserted-reset-pin
                            (edge (cadr frame)) (rom (acl2::stories260k-fixed-rom)) (reference (cadddr frame)))
                 (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (sampled (cadddr frame)))
                 (:instance stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (reference (cadddr frame))
                            (rom (acl2::stories260k-fixed-rom)) (rx (cadr pin)))
                 (:instance stories260k-fit03-a-related-active-clear-matches-the-record-and-enters-the-parked-reply-relation
                            (prior (car frame)) (edge (cadr frame)) (ghost (caddr frame)) (reference (cadddr frame))
                            (cursor (cadddr (cddddr frame))) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                            (acl2::pins pin) (acl2::edge (cadr frame)) (acl2::rom (acl2::stories260k-fixed-rom))
                            (acl2::sampled (cadddr frame))))
           :in-theory (union-theories '(s03-matched-pre-head-interruption-successor-p s03-related-active-clear-entry-p
                                        acl2::tp-pins-p bitp endp
                                        car-cons cdr-cons (:e len) (:e <) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
