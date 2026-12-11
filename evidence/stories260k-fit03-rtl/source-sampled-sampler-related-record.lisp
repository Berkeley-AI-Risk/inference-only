(in-package "SV")
(include-book "source-sampled-sampler-numeric-relation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (common '(s260-source-configuration))
       (work '(s03-observe-sampled-source-edge prior pins edge ghost))
       (ref '(acl2::ts-cycle pins edge acl2::*s14-trained-rom* sampled))
       (saved '(s03-service-sampler-state prior))
       (next `(mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins ,common)))))
    `(defthmd stories260k-fit03-numeric-and-command-agreement-determine-the-actual-preterminal-uart-and-work-record
       (implies (and (acl2::tp-pins-p (list pins)) (equal (car pins) 1)
                     (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                     (< 1 (s03-saved-local-sampler-clock-budget ,saved))
                     (s03-physical-core-engines-are-parked-p prior)
                     (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                     (equal (car ghost) (acl2::tp-get :owner sampled))
                     (s03-sampler-numeric-registers-match-p ,saved sampled))
         (and (s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,work) (mv-nth 0 ,ref)
                                                 (mv-nth 1 ,ref) (mv-nth 2 ,ref))
              (equal (car (mv-nth 2 ,work)) (acl2::tp-get :owner (mv-nth 0 ,ref)))
              (s03-physical-core-engines-are-parked-p ,next)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-synchronized-sampler-registers-determine-the-observed-operands-on-each-preterminal-pin
                                 (common ,common))
                      (:instance stories260k-fit03-a-related-preterminal-sampler-clock-matches-the-full-uart-and-sampler-record
                                 (pin pins)))
                :in-theory (union-theories '(s03-active-sampler-command-history-state-p)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
