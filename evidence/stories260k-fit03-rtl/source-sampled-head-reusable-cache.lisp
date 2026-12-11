(in-package "SV")
(include-book "source-sampled-reached-head-to-fresh-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-cache-handoff"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-reached-head-cache"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-threaded-arithmetic-history-keeps-the-numerical-cache-differences-within-the-head-keys
  (implies (subsetp-equal (caddr (cddddr frame)) acl2::*m5d-head-writes*)
    (subsetp-equal (caddr (cddddr (s03-sampled-hold-frame-after-pins pins frame))) acl2::*m5d-head-writes*))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins pins frame)
           :in-theory (union-theories '(s03-sampled-hold-frame-after-pins s03-sampled-hold-frame-step
                                        acl2::s03-a-core-clock-can-only-remove-keys-from-the-numerical-cache-disagreement-set
                                        endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (prior '(car frame)) (edge '(cadr frame)) (ghost '(caddr frame)) (sampled '(cadddr frame))
       (greedy '(car (cddddr frame))) (shadow '(cadr (cddddr frame))) (dirty '(caddr (cddddr frame)))
       (cursor '(cadddr (cddddr frame)))
       (working '(list 1 0 98 0 0 0 0 0 pos pos))
       (tape `(acl2::tp-get :tape ,sampled))
       (ram `(acl2::tp-get :ram ,sampled))
       (pin-head '(append clear macs))
       (observed `(s03-source-and-reference-state-after-clocks ,pin-head ,prior ,edge ,ghost ,rom ,sampled))
       (head-ref `(cadddr ,observed))
       (base `((s03-sampled-pc98-handoff-ready-p frame pos tail marks)
               (s03-related-sampled-head-entry-p ,prior ,edge ,ghost ,sampled ,cursor pos input-ram)
               (subsetp-equal ,dirty acl2::*m5d-head-writes*)
               (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,pin-head)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pin-head ,edge ,rom ,sampled))))
    `(progn
       (local (defthmd s03-a-ready-pc98-state-has-a-canonical-cache-shadow-and-defined-previous-cache-bits
         (implies (s03-sampled-pc98-handoff-ready-p frame pos tail marks)
           (and (natp pos) (< pos 128)
                (equal (len ,tape) (1+ pos))
                (acl2::s03-sampled-core-fresh-shadow-p ,rom ,sampled ,greedy tail ,shadow ,dirty)
                (equal (acl2::m5d-reference-cursor ,greedy) (acl2::m5d-logical-cursor ,working))
                (s03-idle-cache-matches-reference-p (len ,tape) ,prior ,ram)))
         :hints (("Goal"
                  :use ((:instance s03-the-completed-positions-at-the-output-head-satisfy-the-next-idle-cache-count
                                   (saved ,prior) (ram ,ram) (pc 98) (age 0)
                                   (i 0) (j 0) (k 0) (ell 0) (limit pos)))
                  :in-theory (union-theories '(s03-sampled-pc98-handoff-ready-p s03-sampled-pre-head-memory-matches-p
                                               s03-sampled-source-cursor-aligned-p s14-progress-domain
                                               unsigned-byte-p integer-range-p natp nth
                                               car-cons cdr-cons (:e zp) (:e expt) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-complete-released-head-hands-off-the-physical-cache-and-its-fresh-reference-meaning
         (implies (and ,@base)
           (and (equal (acl2::tp-get :tape ,head-ref) ,tape)
                (acl2::m5d-agree acl2::*m5d-head-writes* (acl2::tp-get :ram ,head-ref)
                                (acl2::m5d-full-ram ,rom ,tape))
                (s03-idle-cache-matches-reference-p (len ,tape) (car ,observed) (acl2::tp-get :ram ,head-ref))))
         :hints (("Goal"
                  :use (s03-a-ready-pc98-state-has-a-canonical-cache-shadow-and-defined-previous-cache-bits
                        (:instance stories260k-fit03-the-actual-complete-related-head-keeps-physical-and-reference-cache-agreement
                                   (prior ,prior) (edge ,edge) (sampled ,sampled) (cursor ,cursor) (cached (len ,tape)))
                        (:instance acl2::stories260k-fit03-the-actual-released-head-preserves-a-canonical-keys-and-values-cache-for-the-requested-tape
                                   (acl2::rom ,rom) (acl2::sampled ,sampled) (acl2::greedy ,greedy)
                                   (acl2::shadow ,shadow) (acl2::dirty ,dirty) (acl2::tail tail)
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge ,edge) (acl2::pos pos))
                        (:instance acl2::s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge ,edge) (acl2::rom ,rom)
                                   (acl2::s ,sampled) (acl2::pos pos))
                        (:instance acl2::s03-every-live-reference-head-prefix-keeps-the-request-tape-and-generator-fields
                                   (acl2::pins ,pin-head) (acl2::edge ,edge) (acl2::rom ,rom)
                                   (acl2::s ,sampled) (acl2::field :tape))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,pin-head) (prior ,prior) (edge ,edge) (ghost ,ghost) (rom ,rom) (reference ,sampled)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p (:e member-equal) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
