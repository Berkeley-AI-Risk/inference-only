(in-package "SV")
(include-book "source-sampled-head-mac-ready-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-then-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-natural-edge-plus-the-number-of-head-pins-is-natural
  (implies (natp edge) (natp (+ edge (len pins))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (tape '(acl2::tp-get :tape sampled))
       (pos `(1- (len ,tape)))
       (fresh `(acl2::s03-fresh-model-before-final-normalization ,rom ,tape))
       (head '(append clear macs))
       (boundary `(s03-source-and-reference-state-after-clocks ,head prior edge ghost ,rom sampled))
       (entry `(car ,boundary)) (entry-edge `(cadr ,boundary))
       (entry-ghost `(caddr ,boundary)) (entry-ref `(cadddr ,boundary))
       (last-pins '(list last-pin))
       (suffix '(append sampling (list last-pin)))
       (history `(append ,head ,suffix))
       (after `(acl2::s03-sampled-reference-after-pins sampling ,entry-edge ,rom ,entry-ref)))
    `(defthmd stories260k-fit03-the-related-normalized-state-matches-the-entire-released-head-and-sampler-through-fresh-commit
       (implies (and (s03-related-sampled-head-entry-p prior edge ghost sampled cursor ,pos ,fresh)
                     (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
                     (equal (len clear) 4096) (equal (len macs) 262144)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled)
                     (acl2::tp-pins-p sampling) (equal (len sampling) 3137)
                     (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p sampling ,entry-edge ,rom ,entry-ref)
                     (acl2::tp-pins-p ,last-pins) (equal (car last-pin) 1)
                     (not (acl2::s03-sampled-reference-receives-clear-p ,after)))
         (acl2::ts-matches ,history (s03-observed-sampled-source-trace ,history prior edge ghost)
                          edge ,rom sampled))
       :hints (("Goal"
                :use ((:instance s03-a-natural-edge-plus-the-number-of-head-pins-is-natural (pins ,head))
                      stories260k-fit03-the-released-sampler-suffix-after-the-related-fresh-head-matches-through-its-fresh-commit
                      (:instance stories260k-fit03-the-released-related-head-matches-every-record-through-any-finite-mac-prefix
                                 (reference sampled) (pos ,pos) (ram ,fresh))
                      (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                 (pins ,head) (rom ,rom) (reference sampled))
                      (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                 (history ,head) (rom ,rom) (reference sampled))
                      (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                 (history ,suffix) (prior ,entry) (edge ,entry-edge) (ghost ,entry-ghost)
                                 (rom ,rom) (reference ,entry-ref))
                      (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                 (prefix ,head) (suffix ,suffix) (source prior) (rom ,rom) (reference sampled))
                      (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                 (history ,history) (rom ,rom) (reference sampled)))
                :in-theory (union-theories '(s03-related-sampled-head-entry-p natp (:e <) (:e binary-+) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
