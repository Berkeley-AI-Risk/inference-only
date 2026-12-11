(in-package "SV")
(include-book "source-sampled-head-mac-initial-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-mac-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-released-history-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-a-binary-source-history-gives-binary-inputs-on-either-side-of-an-appended-boundary
  (implies (and (true-listp clear)
                (acl2::tp-pins-p (append clear macs)))
    (and (acl2::tp-pins-p clear) (acl2::tp-pins-p macs)))
  :hints (("Goal"
           :induct (len clear)
           :in-theory (enable acl2::tp-pins-p binary-append true-listp)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (states `(s03-source-and-reference-state-after-clocks clear prior edge ghost ,rom reference))
       (source `(car ,states)) (at-edge `(cadr ,states)) (after-ghost `(caddr ,states))
       (ref `(cadddr ,states))
       (tx `(cadddr (s03-run-active-sampler-command-history clear prior edge ,rom reference cursor))))
    `(progn
       (defthmd stories260k-fit03-the-released-related-head-matches-every-record-through-any-finite-mac-prefix
         (implies (and (s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
                       (true-listp clear) (acl2::tp-pins-p (append clear macs)) (equal (len clear) 4096)
                       (<= (len macs) 262144)
                       (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                        (append clear macs) edge ,rom reference))
           (acl2::ts-matches (append clear macs)
                            (s03-observed-sampled-source-trace (append clear macs) prior edge ghost)
                            edge ,rom reference))
         :hints (("Goal"
                  :use (s03-a-binary-source-history-gives-binary-inputs-on-either-side-of-an-appended-boundary
                        stories260k-fit03-every-released-clear-phase-from-the-related-normalized-state-establishes-the-full-mac-invariant
                        (:instance acl2::s03-the-reference-release-condition-splits-at-any-history-boundary
                                   (acl2::prefix clear) (acl2::suffix macs) (acl2::edge edge)
                                   (acl2::rom ,rom) (acl2::s reference))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins clear) (rom ,rom))
                        (:instance stories260k-fit03-the-exact-released-clear-prefix-matches-every-service-record-and-enters-the-macs
                                   (pins clear))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history clear) (rom ,rom))
                        (:instance stories260k-fit03-every-released-related-mac-prefix-matches-the-actual-service-records-up-to-and-including-retirement
                                   (pins macs) (prior ,source) (edge ,at-edge) (ghost ,after-ghost)
                                   (reference ,ref) (cursor ,tx))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (prefix clear) (suffix macs) (source prior) (rom ,rom))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history (append clear macs)) (rom ,rom)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p natp (:e <) (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
