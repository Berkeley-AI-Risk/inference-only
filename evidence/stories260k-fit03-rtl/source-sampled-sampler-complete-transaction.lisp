(in-package "SV")
(include-book "source-sampled-sampler-preterminal-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-fresh-choice"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-terminal-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-preterminal-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-single-source-pin-agrees-exactly-when-its-one-record-agrees
  (iff (s03-source-and-reference-clocks-agree-p (list pin) source edge ghost rom sampled)
         (s03-sampled-clock-record-agrees-p rom
            (mv-nth 1 (s03-observe-sampled-source-edge source pin edge ghost))
            (mv-nth 0 (acl2::ts-cycle pin edge rom sampled))
            (mv-nth 1 (acl2::ts-cycle pin edge rom sampled))
            (mv-nth 2 (acl2::ts-cycle pin edge rom sampled))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-and-reference-clocks-agree-p endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-fourth-prefix-result-is-nth-three
  (equal (nth 3 words) (cadddr words))
  :hints (("Goal" :in-theory (enable nth) :do-not-induct t))))

(local (defthmd s03-the-observed-prefix-reference-field-is-the-fourth-saved-result
  (implies (natp edge)
    (equal (cadddr (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))
           (acl2::s03-sampled-reference-after-pins pins edge rom reference)))
  :hints (("Goal"
           :use (s03-the-reference-terminal-state-of-an-observed-pin-prefix-is-the-actual-service-state
                 (:instance s03-fourth-prefix-result-is-nth-three
                            (words (s03-source-and-reference-state-after-clocks pins source edge ghost rom reference))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (rom 'acl2::*s14-trained-rom*)
       (tape '(acl2::tp-get :tape sampled))
       (rng '(acl2::tp-get :rng sampled))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 (1- (len ,tape))) ,fresh ,rom ,tape))
       (head-regs '(s03-service-sampler-state head-start))
       (entry `(s03-service-state-after-pins head head-start ,common))
       (entry-regs `(s03-service-sampler-state ,entry))
       (after `(s03-source-and-reference-state-after-clocks sampling ,entry edge ghost ,rom sampled))
       (source-next `(car ,after))
       (after-edge `(cadr ,after))
       (after-ghost `(caddr ,after))
       (reference-next `(cadddr ,after))
       (counts `(s03-run-active-sampler-command-history sampling ,entry edge ,rom sampled cursor))
       (after-cursor `(nth 3 ,counts))
       (last-pins '(list last-pin))
       (full-pins `(append sampling ,last-pins))
       (choice `(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix ,reference-next)
                      (acl2::tp-get :row-data ,reference-next) (acl2::tp-get :target ,reference-next))
                   511 (acl2::tp-get :selected ,reference-next)))
       (base `((true-listp head) (equal (len head) 266240)
               (mv-nth 2 (s03-run-measured-head-score-clocks head head-start ,common))
               (equal (s03-head-saved-cursor head-start) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault head-start) 0)
               (equal (car ,head-regs) 0) (s03-local-sampler-generator-defined-p ,head-regs)
               (equal ,rng (list (nth 13 ,head-regs) (nth 14 ,head-regs)))
               (s03-physical-normalization-matches-reference-p head-start ,normalized ,tape)
               (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
               (s03-related-active-sampler-state-p ,entry edge ghost sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,entry-regs) 3138)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling edge ,rom sampled)
               (acl2::tp-pins-p ,last-pins) (equal (car last-pin) 1)
               (not (acl2::s03-sampled-reference-receives-clear-p ,reference-next)))))
    `(progn
       (local (defthmd s03-the-released-sampler-prefix-does-not-change-the-input-to-the-fresh-evaluation
         (implies (and ,@base)
           (and (equal (acl2::tp-get :rng ,reference-next) ,rng)
                (equal (acl2::tp-get :tape ,reference-next) ,tape)
                (equal ,source-next (s03-service-state-after-pins sampling ,entry ,common))
                (s03-released-uncleared-sampling-pin-prefix-p sampling ,entry ,common)))
         :hints (("Goal"
                  :use ((:instance s03-the-source-terminal-state-of-an-observed-pin-prefix-is-the-actual-configured-state
                                   (pins sampling) (source ,entry) (reference sampled) (rom ,rom))
                        (:instance s03-the-observed-prefix-reference-field-is-the-fourth-saved-result
                                   (pins sampling) (source ,entry) (reference sampled) (rom ,rom))
                        (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                                   (acl2::pins sampling) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :tape))
                        (:instance acl2::s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
                                   (acl2::pins sampling) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :rng))
                        (:instance stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
                                   (pins sampling) (prior ,entry) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                               car-cons cdr-cons default-car default-cdr (:e binary-+) (:e equal)
                                               (:e member-equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-after-the-released-related-sampling-prefix-the-physical-terminal-cdf-selects-the-fresh-token
         (implies (and ,@base)
           (equal (car (acl2::ts-fresh-sample ,rom ,tape ,rng)) ,choice))
         :hints (("Goal"
                  :use (s03-the-released-sampler-prefix-does-not-change-the-input-to-the-fresh-evaluation
                        (:instance stories260k-fit03-every-related-uncancelled-sampler-prefix-matches-all-observed-records-before-commit
                                   (pins sampling) (prior ,entry))
                        (:instance stories260k-fit03-the-related-last-crossing-chooses-the-fresh-token-after-the-released-head-and-sampler-history
                                   (prior head-start) (sampled ,reference-next) (edge ,after-edge)
                                   (cursor ,after-cursor) (last-pins last-pin)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p acl2::stories260k-fixed-rom
                                               acl2::tp-pins-p len nth car-cons cdr-cons
                                               (:e nth) (:e zp) (:e cdr) (:e equal) (:e len) (:e bitp)
                                               (:e binary-+) (:e unary--) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-sampler-transaction-matches-every-observed-record-through-the-fresh-commit
         (implies (and ,@base)
           (acl2::ts-matches ,full-pins (s03-observed-sampled-source-trace ,full-pins ,entry edge ghost)
                            edge ,rom sampled))
         :hints (("Goal"
                  :use (s03-the-released-sampler-prefix-does-not-change-the-input-to-the-fresh-evaluation
                        s03-after-the-released-related-sampling-prefix-the-physical-terminal-cdf-selects-the-fresh-token
                        (:instance stories260k-fit03-every-related-uncancelled-sampler-prefix-matches-all-observed-records-before-commit
                                   (pins sampling) (prior ,entry))
                        (:instance stories260k-fit03-a-related-terminal-pin-matches-the-full-commit-record-and-starts-the-reference-uart-frame
                                   (prior ,source-next) (pins last-pin) (edge ,after-edge)
                                   (ghost ,after-ghost) (sampled ,reference-next) (cursor ,after-cursor))
                        (:instance s03-a-single-source-pin-agrees-exactly-when-its-one-record-agrees
                                   (pin last-pin) (source ,source-next) (edge ,after-edge) (ghost ,after-ghost)
                                   (rom ,rom) (sampled ,reference-next))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix sampling) (suffix ,last-pins) (source ,entry) (reference sampled) (rom ,rom))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history ,full-pins) (prior ,entry) (reference sampled) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-active-sampler-state-p s03-active-sampler-command-history-state-p
                                               acl2::tp-pins-p nth car-cons cdr-cons
                                               (:e nth) (:e zp) (:e cdr) (:e equal) (:e len) (:e bitp)
                                               (:e binary-+) (:e unary--) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
