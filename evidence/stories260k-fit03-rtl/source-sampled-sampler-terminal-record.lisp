(in-package "SV")
(include-book "source-sampled-sampler-related-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-uart"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-fresh-commit-contract"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-sampler-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-binary-reference-uart-value-survives-the-physical-pin-decoder
  (equal (s260-pin-word (acl2::tp-tx-pin tx) 1 nil) (acl2::tp-tx-pin tx))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::tp-tx-pin (:e s260-pin-word))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-defined-terminal-cdf-ports-give-the-reference-crossing-and-typed-operands
  (implies (and (s03-cdf-physical-fields-match-reference-p pre sampled)
                (equal (s260-pin '("sampler" . "row") pre) 511))
    (and (equal (acl2::tp-get :phase sampled) :cross)
         (equal (acl2::tp-get :row sampled) 511)
         (natp (acl2::tp-get :prefix sampled))
         (integerp (acl2::tp-get :row-data sampled))
         (natp (acl2::tp-get :target sampled))
         (natp (acl2::tp-get :selected sampled))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p
                                        unsigned-byte-p integer-range-p natp)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (ref `(acl2::ts-cycle pins edge ,rom sampled))
       (work '(s03-observe-sampled-source-edge prior pins edge ghost))
       (record `(mv-nth 1 ,work))
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                      (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                   511 (acl2::tp-get :selected sampled)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                   (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (tx `(acl2::tp-get :tx (mv-nth 0 ,ref)))
       (base `((equal (car pins) 1)
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (equal (car (acl2::ts-fresh-sample ,rom ,tape ,rng)) ,choice))))
    `(defthmd stories260k-fit03-a-related-terminal-pin-matches-the-full-commit-record-and-starts-the-reference-uart-frame
       (implies (and ,@base)
         (and (s03-sampled-clock-record-agrees-p ,rom ,record (mv-nth 0 ,ref) (mv-nth 1 ,ref) (mv-nth 2 ,ref))
              (equal (mv-nth 2 ,work) nil)
              (s03-saved-transmit-state-matches-reference-p (mv-nth 0 ,work) ,after ,tx)))
       :hints (("Goal"
                :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                      (:instance stories260k-fit03-the-related-terminal-sampler-pin-emits-the-exact-ordered-effects-and-releases-ownership
                                 (rom ,rom))
                      (:instance stories260k-fit03-a-related-terminal-crossing-starts-the-correct-uart-reply-even-when-wait-is-irrelevant
                                 (rom ,rom))
                      (:instance s03-defined-terminal-cdf-ports-give-the-reference-crossing-and-typed-operands
                                 (pre ,pre))
                      (:instance acl2::s03-the-released-reference-commit-satisfies-the-fresh-evaluation-clause-when-the-last-crossing-selects-its-token
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled))
                      (:instance acl2::s03-the-sampler-effects-of-an-actual-released-reference-pin-use-exact-v2-matching
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)
                                 (acl2::observed (cadr ,record)))
                      s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx)
                :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                             s03-trained-work-edge s03-sampled-clock-record-agrees-p
                                             s03-a-binary-reference-uart-value-survives-the-physical-pin-decoder)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
