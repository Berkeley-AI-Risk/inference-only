(in-package "SV")
(include-book "source-sampled-pre-head-intake-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-parked-reply-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-related-pre-head-intake-and-hold-frames-supply-the-physical-clear-boundary
  (b* (((list prior & & sampled & & & tx-cursor) frame)
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-working-hold-command-frame-p frame)
                  (or (s03-matched-pre-issue-intake-frame-p frame cursor tail marks)
                      (s03-matched-sampled-hold-frame-p frame cursor tail marks idle)))
      (s03-related-active-clear-entry-p prior sampled tx-cursor)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-active-clear-entry-p s03-working-hold-command-frame-p
                                        s03-matched-pre-issue-intake-frame-p s03-matched-sampled-hold-frame-p
                                        car-cons cdr-cons (:e unsigned-byte-p) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthm s03-a-two-contact-list-is-its-first-two-entries
  (implies (and (true-listp pin) (equal (len pin) 2))
    (equal (list (car pin) (cadr pin)) pin))
  :hints (("Goal" :cases ((consp pin))
           :in-theory (enable true-listp len))
          ("Subgoal 1" :cases ((consp (cdr pin)) (consp (cddr pin)))))
  :rule-classes nil))

(local (defthmd s03-an-asserted-rtl-reset-in-a-binary-history-is-a-two-contact-sample
  (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
    (equal (list 0 (cadr pin)) pin))
  :hints (("Goal" :use s03-a-two-contact-list-is-its-first-two-entries
           :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(local (defthmd s03-an-asserted-rtl-reset-does-not-commit-a-reference-token
  (implies (equal (car pin) 0)
    (not (mv-nth 2 (acl2::ts-cycle pin edge rom sampled))))
  :hints (("Goal" :in-theory (enable acl2::ts-cycle) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (source '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (ref '(cadddr frame))
       (cursor '(cadddr (cddddr frame)))
       (observed `(s03-observe-sampled-source-edge ,source pin ,edge ,ghost))
       (cycle `(acl2::ts-cycle pin ,edge ,rom ,ref))
       (next `(mv-nth 0 ,observed)) (next-ghost `(mv-nth 2 ,observed)) (next-ref `(mv-nth 0 ,cycle))
       (next-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,source) ,cursor
                       (s03-reference-transmit-word
                         (s03-transmit-command (mv-nth 1 (s03-trained-work-edge ,source pin))))))
       (coord '(list 1 0 pc age i j k ell pos limit))
       (base `((s03-working-hold-command-frame-p frame)
               (or (s03-matched-pre-issue-intake-frame-p frame ,coord tail marks)
                   (s03-matched-sampled-hold-frame-p frame ,coord tail marks idle))
               (acl2::tp-pins-p (list pin))
               (or (equal (car pin) 0) (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(defthmd stories260k-fit03-reset-or-clear-interrupting-a-related-pre-head-clock-matches-and-restores-the-command-boundary
       (implies (and ,@base)
         (and (s03-source-and-reference-clocks-agree-p (list pin) ,source ,edge ,ghost ,rom ,ref)
              (not (mv-nth 2 ,cycle))
              (if (equal (car pin) 0)
                  (s03-sampled-parked-service-matches-p ,next ,next-ghost ,next-ref nil ,rom)
                (and (s03-related-parked-reply-state-p ,next ,next-ghost (acl2::tp-set :wait 0 ,next-ref) ,next-cursor ,rom)
                     (assoc-equal :rx ,next-ref) (assoc-equal :partial ,next-ref)
                     (equal (nfix (acl2::tp-get :wait ,next-ref)) 0)))))
       :hints (("Goal"
                :cases ((equal (car pin) 0))
                :use (s03-the-related-pre-head-intake-and-hold-frames-supply-the-physical-clear-boundary
                      s03-an-asserted-rtl-reset-in-a-binary-history-is-a-two-contact-sample
                      (:instance s03-an-asserted-rtl-reset-does-not-commit-a-reference-token
                                 (edge ,edge) (rom ,rom) (sampled ,ref))
                      (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                 (prior ,source) (edge ,edge) (ghost ,ghost) (sampled ,ref))
                      (:instance stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
                                 (prior ,source) (edge ,edge) (ghost ,ghost) (reference ,ref) (rom ,rom) (rx (cadr pin)))
                      (:instance stories260k-fit03-a-related-active-clear-matches-the-record-and-enters-the-parked-reply-relation
                                 (prior ,source) (edge ,edge) (ghost ,ghost) (reference ,ref) (cursor ,cursor) (rom ,rom))
                      (:instance acl2::s03-a-released-clear-preempts-the-reference-core-and-sampler-and-rewinds-the-generator
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::sampled ,ref)))
                :in-theory (union-theories '(s03-related-active-clear-entry-p acl2::tp-pins-p bitp endp
                                             car-cons cdr-cons (:e len) (:e <) (:e eql) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
