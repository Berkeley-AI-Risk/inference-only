(in-package "SV")
(include-book "source-sampled-parked-command-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-commit-successor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-command-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (work '(s03-trained-work-edge prior pins))
       (pre `(mv-nth 1 ,work))
       (observer '(s03-observe-sampled-source-edge prior pins edge ghost))
       (reference `(mv-nth 0 (acl2::ts-cycle pins edge ,rom sampled)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                 (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (base '((equal (car pins) 1) (bitp (cadr pins))
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled)))))
    `(progn
       (defthmd s03-the-related-final-crossing-has-the-typed-reference-terminal-arguments
         (implies (and ,@base)
           (and (equal (acl2::tp-get :phase sampled) :cross)
                (equal (acl2::tp-get :row sampled) 511)
                (natp (acl2::tp-get :prefix sampled)) (integerp (acl2::tp-get :row-data sampled))
                (natp (acl2::tp-get :target sampled)) (natp (acl2::tp-get :selected sampled))
                (not (acl2::tp-get :plan sampled)) (not (acl2::tp-get :tx sampled))))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls)
                  :in-theory (union-theories '(s03-related-active-sampler-state-p
                                               s03-active-sampler-command-history-state-p
                                               s03-cdf-physical-fields-match-reference-p
                                               s03-trained-work-edge unsigned-byte-p integer-range-p natp)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-related-released-commit-enters-the-parked-command-state-for-the-next-clock
         (implies (and ,@base (true-listp (acl2::tp-get :tape sampled)))
           (s03-sampled-parked-command-state-p (mv-nth 0 ,observer) (mv-nth 2 ,observer) ,reference ,after))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-sampled-commit-starts-a-matching-reply-with-parked-engines-and-command-state
                        s03-the-related-final-crossing-has-the-typed-reference-terminal-arguments
                        (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled))
                        (:instance acl2::s03-a-released-sampler-pin-retains-the-reference-ram-and-request-fields-through-commit
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::field :plan)))
                  :in-theory (union-theories '(s03-sampled-parked-command-state-p s03-trained-work-edge
                                               (:e member-equal) (:e car) (:e cdr) (:e not) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
