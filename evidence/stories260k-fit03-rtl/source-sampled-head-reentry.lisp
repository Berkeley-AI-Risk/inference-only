(in-package "SV")
(include-book "source-sampled-head-history-to-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-interruption-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-split-sampled-head-pins (pins prior edge ghost reference)
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv clear after-clear) (acl2::s03-split-released-slot-pins 4096 pins edge rom reference)))
    (if (equal (len clear) 4096)
        (b* (((list & at & after) (s03-source-and-reference-state-after-clocks clear prior edge ghost rom reference))
             ((mv macs rest) (acl2::s03-split-released-slot-pins 262144 after-clear at rom after)))
          (mv clear macs rest))
      (mv clear nil after-clear))))

(defund s03-finish-short-head-history (pins prior edge ghost reference cursor)
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv clear macs suffix) (s03-split-sampled-head-pins pins prior edge ghost reference))
       (prefix (append clear macs)))
    (if (consp suffix)
        (b* ((pin (car suffix))
             ((list source at owner after) (s03-source-and-reference-state-after-clocks prefix prior edge ghost rom reference))
             (cursor-next (cadddr (s03-run-active-sampler-command-history prefix prior edge rom reference cursor)))
             (frame (list source at owner after nil nil nil cursor-next)))
          (mv (append prefix (list pin)) (cdr suffix) (s03-sampled-interruption-cursor frame pin)))
      (mv prefix nil nil))))

(local (defthmd s03-an-active-logit-clear-or-mac-relation-has-no-pending-reference-reply
  (implies (or (s03-related-head-clear-boundary-p source pos ghost reference cursor)
               (s03-related-mac-clock-state-p source pos ghost reference cursor))
    (not (acl2::tp-get :tx reference)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-head-clear-boundary-p s03-related-mac-clock-state-p
                                        s03-related-live-head-observer-state-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-binary-head-suffix-is-proper-and-its-first-reset-contact-is-binary
  (implies (acl2::tp-pins-p pins)
    (and (true-listp pins) (implies (consp pins) (or (equal (caar pins) 0) (equal (caar pins) 1)))))
  :hints (("Goal" :induct (acl2::tp-pins-p pins) :in-theory (enable acl2::tp-pins-p bitp true-listp)))))

(local (defthmd s03-a-natural-head-edge-remains-natural-after-its-clear-prefix
  (implies (natp edge) (natp (+ edge (len prefix))))))

(local (defthmd s03-a-released-head-prefix-shorter-than-its-budget-stops-early
  (implies (and (natp budget) (<= (len prefix) budget) (not (equal (len prefix) budget)))
    (< (len prefix) budget))))

(local (defthm s03-a-binary-head-suffix-without-a-clock-is-empty
  (implies (and (acl2::tp-pins-p pins) (not (consp pins))) (equal pins nil))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable acl2::tp-pins-p) :do-not-induct t))))

(local (defthmd s03-an-exhausted-matching-head-history-is-a-service-prefix
  (implies (and (true-listp pins)
                (s03-source-and-reference-clocks-agree-p pins prior edge ghost rom reference))
    (s03-sampled-service-prefix-p pins pins nil prior edge ghost reference nil rom))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-service-prefix-p acl2::append-of-nil
                                        acl2::list-fix-when-true-listp (:e acl2::tp-pins-p) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (clear-split `(acl2::s03-split-released-slot-pins 4096 pins edge ,rom reference))
       (clear `(mv-nth 0 ,clear-split)) (after-clear `(mv-nth 1 ,clear-split))
       (c-state `(s03-source-and-reference-state-after-clocks ,clear prior edge ghost ,rom reference))
       (c-source `(car ,c-state)) (c-edge `(cadr ,c-state)) (c-owner `(caddr ,c-state)) (c-ref `(cadddr ,c-state))
       (c-tx `(cadddr (s03-run-active-sampler-command-history ,clear prior edge ,rom reference cursor)))
       (mac-split `(acl2::s03-split-released-slot-pins 262144 ,after-clear ,c-edge ,rom ,c-ref))
       (macs `(mv-nth 0 ,mac-split)) (after-mac `(mv-nth 1 ,mac-split))
       (mac-state `(s03-source-and-reference-state-after-clocks ,macs ,c-source ,c-edge ,c-owner ,rom ,c-ref))
       (mac-tx `(cadddr (s03-run-active-sampler-command-history ,macs ,c-source ,c-edge ,rom ,c-ref ,c-tx)))
       (head-split '(s03-split-sampled-head-pins pins prior edge ghost reference))
       (head `(append (mv-nth 0 ,head-split) (mv-nth 1 ,head-split)))
       (suffix `(mv-nth 2 ,head-split)) (pin `(car ,suffix))
       (stop-state `(s03-source-and-reference-state-after-clocks ,head prior edge ghost ,rom reference))
       (tx `(cadddr (s03-run-active-sampler-command-history ,head prior edge ,rom reference cursor)))
       (frame `(list (car ,stop-state) (cadr ,stop-state) (caddr ,stop-state) (cadddr ,stop-state) nil nil nil ,tx))
       (at `(cadddr ,stop-state))
       (next-cursor `(s03-sampled-interruption-cursor ,frame ,pin))
       (exhausted `(s03-sampled-service-prefix-p pins ,head nil prior edge ghost reference nil ,rom))
       (completed `(s03-sampled-service-prefix-p pins (append ,head (list ,pin)) (cdr ,suffix)
                                                prior edge ghost reference ,next-cursor ,rom))
       (c-base `((not (equal (len ,clear) 4096))))
       (m-base `((equal (len ,clear) 4096) (not (equal (len ,macs) 262144))))
       (base '((s03-related-sampled-head-entry-p prior edge ghost reference cursor pos ram)
               (natp edge) (acl2::tp-pins-p pins)))
       (short `(or ,@c-base (not (equal (len ,macs) 262144))))
       (facts `((true-listp ,head) (equal (append ,head ,suffix) pins) (acl2::tp-pins-p ,suffix)
                (s03-source-and-reference-clocks-agree-p ,head prior edge ghost ,rom reference)
                (not (acl2::tp-get :tx ,at))
                (implies (consp ,suffix)
                  (or (equal (car ,pin) 0)
                      (and (equal (car ,pin) 1) (acl2::s03-sampled-reference-receives-clear-p ,at)))))))
    `(progn
       (local (defthmd s03-the-short-logit-clear-history-has-no-reply-and-stops-only-at-the-actual-interruption
         (implies (and ,@base ,@c-base) (and ,@facts))
         :hints (("Goal"
                  :use (stories260k-fit03-every-binary-head-clear-history-matches-up-to-exhaustion-interruption-or-mac-entry
                        (:instance s03-a-related-head-entry-is-the-first-of-4096-released-logit-clear-clocks
                                   (sampled reference))
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::budget 4096) (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::reference reference))
                        (:instance stories260k-fit03-every-released-related-logit-clear-prefix-matches-the-actual-records-and-advances-the-clear-budget
                                   (pins ,clear))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,clear) (rom ,rom))
                        (:instance s03-an-active-logit-clear-or-mac-relation-has-no-pending-reference-reply
                                   (source ,c-source) (ghost ,c-owner) (reference ,c-ref) (cursor ,c-tx))
                        (:instance s03-a-binary-head-suffix-is-proper-and-its-first-reset-contact-is-binary (pins ,after-clear))
                        (:instance s03-a-released-head-prefix-shorter-than-its-budget-stops-early (budget 4096) (prefix ,clear)))
                  :in-theory (union-theories '(s03-split-sampled-head-pins acl2::append-when-not-consp acl2::append-of-nil acl2::list-fix-when-true-listp
                                               mv-nth car-cons cdr-cons (:e zp) (:e nfix) (:e natp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-local-short-mac-phase-has-no-pending-reply-and-stops-at-the-interrupting-pin
         (implies (and ,@base ,@m-base)
           (and (not (acl2::tp-get :tx (cadddr ,mac-state)))
                (implies (consp ,after-mac)
                  (or (equal (caar ,after-mac) 0)
                      (and (equal (caar ,after-mac) 1)
                           (acl2::s03-sampled-reference-receives-clear-p (cadddr ,mac-state)))))))
         :hints (("Goal"
                  :use (stories260k-fit03-every-binary-head-clear-history-matches-up-to-exhaustion-interruption-or-mac-entry
                        (:instance stories260k-fit03-every-binary-mac-history-matches-up-to-exhaustion-interruption-or-retirement
                                   (pins ,after-clear) (prior ,c-source) (edge ,c-edge) (ghost ,c-owner) (reference ,c-ref) (cursor ,c-tx))
                        (:instance acl2::s03-the-released-phase-split-of-a-binary-history-qualifies-both-parts-and-the-first-stop-pin
                                   (acl2::budget 262144) (acl2::pins ,after-clear) (acl2::edge ,c-edge) (acl2::rom ,rom) (acl2::reference ,c-ref))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,clear) (rom ,rom))
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,macs) (prior ,c-source) (edge ,c-edge) (ghost ,c-owner) (rom ,rom) (reference ,c-ref))
                        (:instance s03-a-natural-head-edge-remains-natural-after-its-clear-prefix (prefix ,clear))
                        (:instance s03-an-active-logit-clear-or-mac-relation-has-no-pending-reference-reply
                                   (source (car ,mac-state)) (ghost (caddr ,mac-state)) (reference (cadddr ,mac-state)) (cursor ,mac-tx))
                        (:instance s03-a-binary-head-suffix-is-proper-and-its-first-reset-contact-is-binary (pins ,after-mac))
                        (:instance s03-a-released-head-prefix-shorter-than-its-budget-stops-early (budget 262144) (prefix ,macs)))
                  :in-theory (union-theories '(natp car-cons cdr-cons (:e nfix) (:e natp) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-short-mac-history-has-no-reply-and-stops-only-at-the-actual-interruption
         (implies (and ,@base ,@m-base) (and ,@facts))
         :hints (("Goal"
                  :use (s03-the-local-short-mac-phase-has-no-pending-reply-and-stops-at-the-interrupting-pin
                        (:instance stories260k-fit03-every-binary-head-history-matches-through-exhaustion-interruption-or-sampler-entry
                                   (sampled reference))
                        (:instance s03-the-observer-state-from-consecutive-pin-histories-is-the-composed-successor
                                   (prefix ,clear) (suffix ,macs) (rom ,rom)))
                  :in-theory (union-theories '(s03-split-sampled-head-pins acl2::true-listp-of-append
                                               mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-exhaustion-during-the-head-consumes-the-entire-physical-history
         (implies (and ,@base ,short (not (consp ,suffix))) ,exhausted)
         :hints (("Goal"
                  :cases ((equal (len ,clear) 4096))
                  :use (s03-the-short-logit-clear-history-has-no-reply-and-stops-only-at-the-actual-interruption
                        s03-the-short-mac-history-has-no-reply-and-stops-only-at-the-actual-interruption
                        (:instance s03-a-binary-head-suffix-without-a-clock-is-empty (pins ,suffix))
                        (:instance s03-an-exhausted-matching-head-history-is-a-service-prefix (pins ,head) (rom ,rom)))
                  :in-theory (union-theories '(s03-split-sampled-head-pins acl2::append-of-nil
                                               acl2::list-fix-when-true-listp mv-nth car-cons cdr-cons
                                               (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-an-interrupted-head-matches-through-its-stopping-pin-and-resumes
         (implies (and ,@base ,short (consp ,suffix)) ,completed)
         :hints (("Goal"
                  :cases ((equal (len ,clear) 4096))
                  :use (s03-the-short-logit-clear-history-has-no-reply-and-stops-only-at-the-actual-interruption
                        s03-the-short-mac-history-has-no-reply-and-stops-only-at-the-actual-interruption
                        stories260k-fit03-every-binary-head-clear-history-matches-up-to-exhaustion-interruption-or-mac-entry
                        (:instance stories260k-fit03-every-binary-head-history-matches-through-exhaustion-interruption-or-sampler-entry
                                   (sampled reference))
                        (:instance s03-the-interrupting-reset-or-clear-returns-control-at-the-next-physical-pin
                                   (prefix ,head) (suffix ,suffix) (frame ,frame) (start edge) (sampled reference)))
                  :in-theory (union-theories '(s03-split-sampled-head-pins acl2::append-of-nil acl2::list-fix-when-true-listp
                                               mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-an-unfinished-head-history-exhausts-its-pins-or-resumes-from-the-actual-interruption
         (implies (and ,@base ,short)
           (b* (((mv used rest next-tx) (s03-finish-short-head-history pins prior edge ghost reference cursor)))
             (s03-sampled-service-prefix-p pins used rest prior edge ghost reference next-tx ,rom)))
         :hints (("Goal"
                  :use (s03-exhaustion-during-the-head-consumes-the-entire-physical-history
                        s03-an-interrupted-head-matches-through-its-stopping-pin-and-resumes)
                  :in-theory (union-theories '(s03-finish-short-head-history mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
