(in-package "SV")
(include-book "source-sampled-pre-head-logit-clear-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-to-related-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-derived-hold-headers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-logit-fresh-vector"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-pc98-has-a-natural-token-position-within-the-source-counter-width
  (implies (s14-progress-domain (list 1 0 98 0 0 0 0 0 pos pos))
    (and (natp pos) (< pos 128)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p natp
                                        car-cons cdr-cons (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (ram '(acl2::tp-get :ram sampled))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ,fresh ,rom ,tape))
       (lane `(s03-physical-normalization-matches-reference-p-witness prior ,normalized ,tape)))
    `(defthmd stories260k-fit03-the-physical-normalization-bank-at-pc98-also-agrees-with-every-fresh-lane
       (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 98 0 0 0 0 0 pos pos))
                     (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                     (equal (len tail) 2) (true-listp (acl2::tp-get :plan sampled))
                     (not (acl2::tp-get :tx sampled))
                     (acl2::s03-marked-normalization-lanes-are-clean-p marks dirty))
         (s03-physical-normalization-matches-reference-p prior ,normalized ,tape))
       :hints (("Goal"
                :use (s03-pc98-has-a-natural-token-position-within-the-source-counter-width
                      stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                      stories260k-fit03-the-reached-pc98-physical-normalization-bank-matches-every-lane-of-the-actual-reference-ram
                      (:instance acl2::stories260k-fit03-the-logit-clear-boundary-has-the-canonical-fresh-normalized-state
                                 (acl2::rom ,rom) (acl2::sampled sampled) (acl2::greedy greedy)
                                 (acl2::tail tail) (acl2::shadow shadow) (acl2::dirty dirty) (acl2::pos pos))
                      (:instance acl2::stories260k-fit03-the-ready-logit-clear-and-mac-plan-requires-every-normalized-input-lane-to-be-defined
                                 (acl2::lane ,lane) (acl2::pos pos) (acl2::marks marks))
                      (:instance acl2::stories260k-fit03-each-marked-normalization-lane-reads-the-same-word-in-the-cached-and-canonical-ram
                                 (acl2::lane ,lane) (acl2::rom ,rom) (acl2::sampled sampled)
                                 (acl2::greedy greedy) (acl2::tail tail) (acl2::shadow shadow)
                                 (acl2::dirty dirty) (acl2::marks marks))
                      (:instance s03-physical-normalization-matches-reference-p-necc
                                 (normalized ,ram) (tape ,tape) (lane ,lane)))
                :expand ((s03-physical-normalization-matches-reference-p prior ,normalized ,tape))
                :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                             acl2::s03-reference-logit-clear-pin-state-p acl2::s03-scratch-state-ready-p
                                             nth car-cons cdr-cons (:e nfix) (:e zp) (:e equal) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(defthmd stories260k-fit03-the-reached-pc98-frame-with-its-actual-normalization-input-enters-the-head-invariant
  (b* (((list prior edge ghost sampled greedy shadow dirty cursor) frame)
       (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape sampled)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 98 0 0 0 0 0 pos pos))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (len tail) 2) (true-listp (acl2::tp-get :plan sampled))
                  (not (acl2::tp-get :tx sampled))
                  (s03-working-hold-command-frame-p frame)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (equal (car ghost) (acl2::tp-get :owner sampled))
                  (equal (car (s03-service-sampler-state prior)) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                  (equal (acl2::tp-get :ram sampled)
                         (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) actual-input-ram rom tape)))
      (s03-related-sampled-head-entry-p prior edge ghost sampled cursor pos actual-input-ram)))
  :hints (("Goal"
           :use ((:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                            (prior (car frame)))
                 (:instance stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                            (prior (car frame)) (sampled (cadddr frame)) (greedy (car (cddddr frame)))
                            (shadow (cadr (cddddr frame))) (dirty (caddr (cddddr frame))))
                 (:instance stories260k-fit03-the-reached-pc98-physical-normalization-bank-matches-every-lane-of-the-actual-reference-ram
                            (prior (car frame)) (sampled (cadddr frame)) (greedy (car (cddddr frame)))
                            (shadow (cadr (cddddr frame))) (dirty (caddr (cddddr frame)))))
           :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-working-hold-command-frame-p
                                        s03-head-command-state-p nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
