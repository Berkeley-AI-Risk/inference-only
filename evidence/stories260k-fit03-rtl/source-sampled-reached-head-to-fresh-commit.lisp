(in-package "SV")
(include-book "source-sampled-pre-head-paired-head-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-cached-head-to-fresh-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-remaining-prefix-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-pc98-handoff-ready-p (frame pos tail marks)
  (b* (((list prior & ghost sampled greedy shadow dirty cursor) frame)
       (rom (acl2::stories260k-fixed-rom)))
    (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 98 0 0 0 0 0 pos pos))
         (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
         (equal (len tail) 2)
         (true-listp (acl2::tp-get :plan sampled))
         (not (acl2::tp-get :tx sampled))
         (s03-working-hold-command-frame-p frame)
         (s03-saved-transmit-state-matches-reference-p prior cursor nil)
         (equal (car ghost) (acl2::tp-get :owner sampled))
         (equal (car (s03-service-sampler-state prior)) 0)
         (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
         (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
         (acl2::s03-marked-normalization-lanes-are-clean-p marks dirty))))

(local (defthmd s03-the-working-logit-clear-limit-is-the-natural-final-position
  (implies (and (equal cursor (list 1 0 98 0 0 0 0 0 pos pos))
                (s14-progress-domain cursor))
    (equal (fix (nth 9 cursor)) pos))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p fix
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reached-head-reference-tape-length-selects-its-final-position
  (implies (s03-sampled-pc98-handoff-ready-p frame pos tail marks)
    (equal (1- (len (acl2::tp-get :tape (cadddr frame)))) pos))
  :hints (("Goal"
           :use ((:instance s03-the-working-logit-clear-limit-is-the-natural-final-position
                            (cursor (s03-pre-head-saved-cursor (car frame)))))
           :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p s03-sampled-pre-head-memory-matches-p
                                        s03-sampled-source-cursor-aligned-p nth car-cons cdr-cons
                                        acl2::fold-consts-in-+ acl2::unicity-of-0
                                        (:e zp) (:e binary-+) (:e unary--) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame))
       (sampled '(cadddr frame)) (cursor '(cadddr (cddddr frame)))
       (tape `(acl2::tp-get :tape ,sampled))
       (rms '(acl2::tp-rms :final :x 64 0 pos))
       (fresh-before `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (canonical `(acl2::tp-run-plan ,rms ,fresh-before ,rom ,tape))
       (actual-input '(acl2::tp-get :ram normalization-start))
       (actual-after `(acl2::s03-sampled-reference-after-pins normalization normalization-edge ,rom normalization-start))
       (norm-plan-suffix '(list (acl2::s03-reference-head-clear-block pos) (acl2::s03-reference-head-logit-block pos)))
       (head '(append clear macs))
       (prefix `(s03-source-and-reference-state-after-clocks ,head ,prior ,edge ,ghost ,rom ,sampled))
       (at-sampler `(cadddr ,prefix)) (sampler-edge `(cadr ,prefix))
       (sampler-after `(acl2::s03-sampled-reference-after-pins sampling ,sampler-edge ,rom ,at-sampler))
       (suffix '(append sampling (list last-pin)))
       (all-pins `(append ,head ,suffix))
       (base `((s03-sampled-pc98-handoff-ready-p frame pos tail marks)
                (equal ,sampled ,actual-after)
                (equal (acl2::tp-get :index normalization-start) 0)
                (car (acl2::s03-reference-prefix-history
                       normalization normalization-edge ,rom normalization-start ,rms ,norm-plan-suffix))))
       (frame-projections `((prior ,prior) (sampled ,sampled) (greedy (car (cddddr frame)))
                            (shadow (cadr (cddddr frame))) (dirty (caddr (cddddr frame))))))
    `(progn
       (local (defthmd s03-the-paired-pc98-handoff-uses-the-actual-normalization-run-and-has-fresh-input-lanes
         (implies (and ,@base)
           (and (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos ,actual-input)
                (s03-physical-normalization-matches-reference-p ,prior ,canonical ,tape)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                                   ,@frame-projections)
                        (:instance stories260k-fit03-the-physical-normalization-bank-at-pc98-also-agrees-with-every-fresh-lane
                                   ,@frame-projections)
                        (:instance acl2::stories260k-fit03-the-reference-memory-at-the-completed-normalization-boundary-is-the-actual-entry-ram-run-through-normalization
                                   (acl2::pins normalization) (acl2::edge normalization-edge) (acl2::rom ,rom)
                                   (acl2::engine normalization-start) (acl2::pos pos) (acl2::untouched ,norm-plan-suffix))
                        (:instance acl2::s03-the-actual-released-prefix-history-keeps-the-completed-prefix-memory
                                   (acl2::pins normalization) (acl2::edge normalization-edge) (acl2::rom ,rom)
                                   (acl2::engine normalization-start) (acl2::prefix ,rms) (acl2::untouched ,norm-plan-suffix))
                        (:instance stories260k-fit03-the-reached-pc98-frame-with-its-actual-normalization-input-enters-the-head-invariant
                                   (actual-input-ram ,actual-input)))
                  :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p acl2::s03-reference-logit-clear-pin-state-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-from-the-reached-pc98-cache-state-the-entire-released-head-and-sampler-produce-the-fresh-commit
         (implies (and ,@base
                       (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
                       (equal (len clear) 4096) (equal (len macs) 262144)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head ,edge ,rom ,sampled)
                       (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling ,sampler-edge ,rom ,at-sampler)
                       (acl2::tp-pins-p (list last-pin)) (equal (car last-pin) 1)
                       (not (acl2::s03-sampled-reference-receives-clear-p ,sampler-after)))
           (acl2::ts-matches ,all-pins
                            (s03-observed-sampled-source-trace ,all-pins ,prior ,edge ,ghost)
                            ,edge ,rom ,sampled))
         :hints (("Goal"
                  :use (s03-the-paired-pc98-handoff-uses-the-actual-normalization-run-and-has-fresh-input-lanes
                        s03-the-reached-head-reference-tape-length-selects-its-final-position
                        (:instance stories260k-fit03-the-related-cached-head-and-sampler-match-each-released-record-through-fresh-commit
                                   (prior ,prior) (edge ,edge) (ghost ,ghost) (sampled ,sampled) (cursor ,cursor)
                                   (actual-input-ram ,actual-input)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
