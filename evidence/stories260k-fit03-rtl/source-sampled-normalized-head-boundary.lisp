(in-package "SV")
(include-book "source-sampled-reached-head-to-fresh-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame))
       (sampled '(cadddr frame)) (cursor '(cadddr (cddddr frame)))
       (tape `(acl2::tp-get :tape ,sampled))
       (rms '(acl2::tp-rms :final :x 64 0 pos))
       (suffix '(list (acl2::s03-reference-head-clear-block pos) (acl2::s03-reference-head-logit-block pos)))
       (actual `(acl2::s03-sampled-reference-after-pins normalization normalization-edge ,rom normalization-start))
       (actual-input '(acl2::tp-get :ram normalization-start))
       (canonical `(acl2::tp-run-plan ,rms (acl2::s03-fresh-model-before-final-normalization ,rom ,tape) ,rom ,tape))
       (checked `(acl2::s03-reference-prefix-history normalization normalization-edge ,rom normalization-start ,rms ,suffix))
       (projections `((prior ,prior) (sampled ,sampled) (greedy (car (cddddr frame)))
                      (shadow (cadr (cddddr frame))) (dirty (caddr (cddddr frame))))))
    `(defthmd stories260k-fit03-the-checked-normalization-history-establishes-the-actual-head-entry-before-any-head-pin
       (implies (and (s03-sampled-pc98-handoff-ready-p frame pos tail marks)
                     (equal ,sampled ,actual)
                     (equal (acl2::tp-get :index normalization-start) 0)
                     (car ,checked))
         (and (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos ,actual-input)
              (s03-physical-normalization-matches-reference-p ,prior ,canonical ,tape)))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                                 ,@projections)
                      (:instance stories260k-fit03-the-physical-normalization-bank-at-pc98-also-agrees-with-every-fresh-lane
                                 ,@projections)
                      (:instance acl2::stories260k-fit03-the-reference-memory-at-the-completed-normalization-boundary-is-the-actual-entry-ram-run-through-normalization
                                 (acl2::pins normalization) (acl2::edge normalization-edge) (acl2::rom ,rom)
                                 (acl2::engine normalization-start) (acl2::pos pos) (acl2::untouched ,suffix))
                      (:instance acl2::s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
                                 (acl2::pins normalization) (acl2::edge normalization-edge) (acl2::rom ,rom)
                                 (acl2::engine normalization-start) (acl2::prefix ,rms) (acl2::untouched ,suffix))
                      (:instance stories260k-fit03-the-reached-pc98-frame-with-its-actual-normalization-input-enters-the-head-invariant
                                 (actual-input-ram ,actual-input)))
                :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p acl2::s03-reference-logit-clear-pin-state-p)
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(defthmd s03-a-related-head-entry-is-the-first-of-4096-released-logit-clear-clocks
  (implies (s03-related-sampled-head-entry-p prior edge ghost sampled cursor pos ram)
    (and (natp edge)
         (s03-related-head-clear-boundary-p prior pos ghost sampled cursor)
         (equal (acl2::s03-reference-logit-clear-clocks-left pos sampled) 4096)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-related-head-clear-boundary-p
                                        s03-related-live-head-observer-state-p s03-clear-copy-latch-ready-p
                                        s03-synchronized-head-clocks-p s03-head-live-cursor-p s03-head-clocks-left
                                        acl2::s03-reference-head-clock-state-p acl2::s03-reference-head-clocks-left
                                        acl2::s03-reference-logit-clear-pin-state-p acl2::s03-reference-logit-clear-clocks-left
                                        nth car-cons cdr-cons (:e len) (:e zp) (:e nfix) (:e <) (:e equal)
                                        (:e binary-+) (:e binary-*) (:e unary--) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
