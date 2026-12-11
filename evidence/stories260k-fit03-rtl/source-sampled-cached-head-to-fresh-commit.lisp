(in-package "SV")
(include-book "source-sampled-head-to-related-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-ready-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-complete-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (pos `(1- (len ,tape)))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (fresh-normalized `(acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 ,pos) ,fresh ,rom ,tape))
       (head '(append clear macs))
       (boundary `(s03-source-and-reference-state-after-clocks ,head prior edge ghost ,rom sampled))
       (entry `(car ,boundary))
       (entry-edge `(cadr ,boundary))
       (entry-ghost `(caddr ,boundary))
       (entry-ref `(cadddr ,boundary))
       (entry-cursor `(cadddr (s03-run-active-sampler-command-history ,head prior edge ,rom sampled cursor)))
       (last-pins '(list last-pin))
       (full '(append sampling (list last-pin)))
       (history `(append ,head ,full))
       (after `(acl2::s03-sampled-reference-after-pins sampling ,entry-edge ,rom ,entry-ref))
       (head-hyp `((s03-related-sampled-head-entry-p prior edge ghost sampled cursor ,pos actual-input-ram)
                   (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
                   (equal (len clear) 4096) (equal (len macs) 262144)
                   (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-cached-sampler-entry-keeps-the-original-physical-tape-and-seed
         (implies (and ,@head-hyp)
           (let ((regs (s03-service-sampler-state prior)))
             (and (equal (acl2::tp-get :tape ,entry-ref) ,tape)
                  (equal (acl2::tp-get :rng ,entry-ref) (list (nth 13 regs) (nth 14 regs)))
                  (s03-local-sampler-generator-defined-p regs))))
         :hints (("Goal"
                  :use ((:instance s03-aligned-command-state-gives-the-reference-seed-and-generator-directly-from-the-sampler
                                   (saved prior))
                        (:instance acl2::s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::pos ,pos))
                        (:instance acl2::s03-every-live-reference-head-prefix-keeps-the-request-tape-and-generator-fields
                                   (acl2::pins ,head) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :tape))
                        (:instance acl2::s03-every-live-reference-head-prefix-keeps-the-request-tape-and-generator-fields
                                   (acl2::pins ,head) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled) (acl2::field :rng))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (rom ,rom) (reference sampled)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-head-command-state-p
                                               (:e member-equal) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd s03-the-released-sampler-suffix-from-a-matched-cached-head-preserves-the-fresh-commit
         (implies (and ,@head-hyp
                       (s03-physical-normalization-matches-reference-p prior ,fresh-normalized ,tape)
                       (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling ,entry-edge ,rom ,entry-ref)
                       (acl2::tp-pins-p ,last-pins) (equal (car last-pin) 1)
                       (not (acl2::s03-sampled-reference-receives-clear-p ,after)))
           (acl2::ts-matches ,full (s03-observed-sampled-source-trace ,full ,entry ,entry-edge ,entry-ghost)
                            ,entry-edge ,rom ,entry-ref))
         :hints (("Goal"
                  :use (s03-the-cached-sampler-entry-keeps-the-original-physical-tape-and-seed
                        (:instance stories260k-fit03-the-released-related-head-enters-the-complete-active-sampler-relation
                                   (pos ,pos) (ram actual-input-ram))
                        (:instance stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                                   (pos ,pos))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (rom ,rom) (reference sampled))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins sampling) (prior ,entry) (edge ,entry-edge) (ghost ,entry-ghost)
                                   (rom ,rom) (reference ,entry-ref))
                        (:instance stories260k-fit03-the-released-sampler-transaction-matches-every-observed-record-through-the-fresh-commit
                                   (head ,head) (head-start prior) (edge ,entry-edge) (ghost ,entry-ghost)
                                   (sampled ,entry-ref) (cursor ,entry-cursor)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p acl2::stories260k-fixed-rom
                                               acl2::len-of-append acl2::true-listp-of-append natp
                                               (:e binary-+) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd stories260k-fit03-the-related-cached-head-and-sampler-match-each-released-record-through-fresh-commit
         (implies (and ,@head-hyp
                       (s03-physical-normalization-matches-reference-p prior ,fresh-normalized ,tape)
                       (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling ,entry-edge ,rom ,entry-ref)
                       (acl2::tp-pins-p ,last-pins) (equal (car last-pin) 1)
                       (not (acl2::s03-sampled-reference-receives-clear-p ,after)))
           (acl2::ts-matches ,history (s03-observed-sampled-source-trace ,history prior edge ghost)
                            edge ,rom sampled))
         :hints (("Goal"
                  :use (s03-the-released-sampler-suffix-from-a-matched-cached-head-preserves-the-fresh-commit
                        (:instance stories260k-fit03-the-released-related-head-matches-every-record-through-any-finite-mac-prefix
                                   (reference sampled) (pos ,pos) (ram actual-input-ram))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (rom ,rom) (reference sampled))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history ,head) (rom ,rom) (reference sampled))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history ,full) (prior ,entry) (edge ,entry-edge) (ghost ,entry-ghost)
                                   (rom ,rom) (reference ,entry-ref))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix ,head) (suffix ,full) (source prior) (rom ,rom) (reference sampled))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history ,history) (rom ,rom) (reference sampled)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p acl2::len-of-append natp
                                               (:e <) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
