(in-package "SV")
(include-book "source-sampled-sampler-numeric-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-related-control-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-related-active-sampler-state-p (source edge ghost sampled cursor)
  (and (s03-active-sampler-command-history-state-p source edge sampled cursor)
       (s03-physical-core-engines-are-parked-p source)
       (equal (car ghost) (acl2::tp-get :owner sampled))
       (s03-sampler-numeric-registers-match-p (s03-service-sampler-state source) sampled)))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (observer '(s03-observe-sampled-source-edge prior pins edge ghost))
       (reference `(acl2::ts-cycle pins edge ,rom sampled))
       (next `(mv-nth 0 ,observer))
       (ref-next `(mv-nth 0 ,reference))
       (cursor-next '(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                      (s03-reference-transmit-word
                        (s03-transmit-command (mv-nth 1 (s03-trained-work-edge prior pins))))))
       (left '(s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior))))
    `(defthmd stories260k-fit03-a-related-preterminal-sampler-pin-matches-its-record-and-preserves-the-full-relation
       (implies (and (acl2::tp-pins-p (list pins)) (equal (car pins) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                     (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                     (< 1 ,left))
         (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,observer) ,ref-next (mv-nth 1 ,reference)
                                                 (mv-nth 2 ,reference))
              (s03-related-active-sampler-state-p ,next (1+ edge) (mv-nth 2 ,observer) ,ref-next ,cursor-next)
              (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,next)) (1- ,left))))
       :hints (("Goal"
                :use (stories260k-fit03-numeric-and-command-agreement-determine-the-actual-preterminal-uart-and-work-record
                      (:instance stories260k-fit03-related-preterminal-controls-and-command-successor-supply-the-numeric-pin-and-generator
                                 (pin pins) (rom ,rom))
                      stories260k-fit03-every-related-released-preterminal-pin-preserves-the-numeric-sampler-relation
                      s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                             s03-trained-work-edge)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
