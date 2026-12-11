(in-package "SV")
(include-book "source-sampled-head-mac-clock-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-no-columns-of-an-addressed-row-have-retired-at-the-start-of-the-head
  (implies (unsigned-byte-p 9 probe)
    (equal (acl2::s03-reference-head-retired-columns 0 probe) 0))
  :hints (("Goal"
           :in-theory (enable acl2::s03-reference-head-retired-columns unsigned-byte-p integer-range-p min max)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (states `(s03-source-and-reference-state-after-clocks clear prior edge ghost ,rom reference))
       (source `(car ,states)) (at-edge `(cadr ,states)) (after-ghost `(caddr ,states))
       (ref `(cadddr ,states))
       (tx `(cadddr (s03-run-active-sampler-command-history clear prior edge ,rom reference cursor)))
       (probe `(s03-related-head-logit-bank-p-witness ,source ,ref 0))
       (lane `(s03-related-head-normalization-bank-p-witness ,source ,ref))
       (base `((s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
               (true-listp clear) (acl2::tp-pins-p clear) (equal (len clear) 4096)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p clear edge ,rom reference))))
    `(progn
       (local (defthmd s03-the-completed-clearing-history-establishes-the-paired-mac-scratch-invariants
         (implies (and ,@base)
           (and (s03-related-head-logit-bank-p ,source ,ref 0)
                (s03-related-head-normalization-bank-p ,source ,ref)))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-the-exact-cleared-mac-entry-has-identical-zero-logits-and-signed-normalization
                                   (pins clear) (probe ,probe) (lane 0))
                        (:instance stories260k-fit03-the-exact-cleared-mac-entry-has-identical-zero-logits-and-signed-normalization
                                   (pins clear) (probe 0) (lane ,lane))
                        (:instance s03-no-columns-of-an-addressed-row-have-retired-at-the-start-of-the-head
                                   (probe ,probe))
                        acl2::s03-the-zero-cleared-reference-logit-starts-the-partial-dot-bound)
                  :expand ((s03-related-head-logit-bank-p ,source ,ref 0)
                           (s03-related-head-normalization-bank-p ,source ,ref))
                  :in-theory (union-theories '((:e unsigned-byte-p) (:e loghead) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-released-clear-phase-from-the-related-normalized-state-establishes-the-full-mac-invariant
         (implies (and ,@base)
           (and (s03-related-mac-clock-state-p ,source pos ,after-ghost ,ref ,tx)
                (equal (s03-head-clocks-left (s03-head-saved-cursor ,source)) 262144)
                (equal ,at-edge (+ edge 4096))))
         :hints (("Goal"
                  :use (s03-the-completed-clearing-history-establishes-the-paired-mac-scratch-invariants
                        (:instance stories260k-fit03-the-exact-released-clear-prefix-matches-every-service-record-and-enters-the-macs
                                   (pins clear))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins clear) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-mac-clock-state-p s03-related-sampled-head-entry-p
                                               s03-tied-logit-pipeline-matches-p
                                               s03-related-mac-read-history-p s03-related-mac-score-maximum-p
                                               acl2::s03-reference-head-mac-entry-p
                                               (:e s03-head-clocks-left) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
