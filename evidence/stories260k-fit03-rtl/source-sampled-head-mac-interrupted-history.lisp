(in-package "SV")
(include-book "source-sampled-head-mac-to-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-clear-interruption"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-parked-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-asserted-binary-reset-pin-has-the-canonical-two-field-shape
  (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
    (equal (list 0 (cadr pin)) pin))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p len true-listp) :do-not-induct t))))

(local (defthmd s03-an-asserted-reference-reset-does-not-commit-a-token
  (implies (equal (car pin) 0)
    (not (mv-nth 2 (acl2::ts-cycle pin edge rom reference))))
  :hints (("Goal" :in-theory (enable acl2::ts-cycle) :do-not-induct t))))

(local (defthmd s03-a-reset-or-clear-of-the-related-live-mac-has-the-actual-matching-clock-record
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv & record &) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv next effects commit) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (s03-related-mac-clock-state-p prior pos ghost reference cursor)
                  (acl2::tp-pins-p (list pin))
                  (or (equal (car pin) 0) (acl2::s03-sampled-reference-receives-clear-p reference)))
      (and (s03-sampled-clock-record-agrees-p rom record next effects commit)
           (not commit))))
  :hints (("Goal"
           :cases ((equal (car pin) 0))
           :use (s03-an-asserted-binary-reset-pin-has-the-canonical-two-field-shape
                 (:instance s03-an-asserted-reference-reset-does-not-commit-a-token (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-an-asserted-reset-establishes-the-matched-parked-service-invariant
                            (rx (cadr pin)) (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-a-clear-interrupting-the-related-live-head-matches-the-record-and-rewinds-the-session
                            (tx-cursor cursor)))
           :in-theory (union-theories '(s03-related-mac-clock-state-p acl2::tp-pins-p bitp
                                        car-cons cdr-cons
                                        (:e endp) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-first-pin-of-a-nonempty-binary-source-history-is-a-binary-singleton
  (implies (and (consp suffix) (acl2::tp-pins-p suffix))
    (acl2::tp-pins-p (list (car suffix))))
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (left '(s03-head-clocks-left (s03-head-saved-cursor prior)))
       (count `(acl2::s03-reference-released-prefix-length pins edge ,rom reference ,left))
       (prefix `(take ,count pins))
       (suffix `(nthcdr ,count pins))
       (pin `(car ,suffix))
       (boundary `(s03-source-and-reference-state-after-clocks ,prefix prior edge ghost ,rom reference))
       (after `(car ,boundary)) (at `(cadr ,boundary)) (owner `(caddr ,boundary)) (ref `(cadddr ,boundary))
       (after-cursor `(cadddr (s03-run-active-sampler-command-history ,prefix prior edge ,rom reference cursor)))
       (last `(list ,pin))
       (history `(append ,prefix ,last)))
    `(defthmd stories260k-fit03-an-interrupted-mac-history-matches-all-service-records-including-the-first-reset-or-clear
       (implies (and (natp edge) (acl2::tp-pins-p pins)
                     (s03-related-mac-clock-state-p prior pos ghost reference cursor)
                     (< ,count ,left) (< ,count (len pins)))
         (acl2::ts-matches ,history (s03-observed-sampled-source-trace ,history prior edge ghost)
                          edge ,rom reference))
       :hints (("Goal"
                :use (stories260k-fit03-the-released-part-of-an-arbitrary-mac-input-history-matches-through-the-interruption-boundary
                      (:instance s03-the-first-pin-of-a-nonempty-binary-source-history-is-a-binary-singleton (suffix ,suffix))
                      (:instance s03-a-reset-or-clear-of-the-related-live-mac-has-the-actual-matching-clock-record
                                 (prior ,after) (edge ,at) (ghost ,owner) (reference ,ref) (cursor ,after-cursor) (pin ,pin))
                      (:instance s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
                                 (prior ,after) (edge ,at) (ghost ,owner) (sampled ,ref) (pin ,pin))
                      (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                 (rom ,rom) (history ,prefix))
                      (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                 (rom ,rom) (source prior) (prefix ,prefix) (suffix ,last))
                      (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                 (rom ,rom) (history ,history)))
                :in-theory (theory 'minimal-theory)
                :do-not '(preprocess)
                :do-not-induct t)))))
