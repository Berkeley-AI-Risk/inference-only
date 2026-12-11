(in-package "SV")
(include-book "source-sampled-compute-core-safety"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-commit-to-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reusable-reply-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-terminal-commit-field-update-keeps-the-other-reference-pairs
  (equal (assoc-equal key (acl2::tp-set field value reference))
         (if (equal key field) (cons field value) (assoc-equal key reference)))
  :hints (("Goal" :induct (put-assoc-equal field value reference)
           :in-theory (enable acl2::tp-set put-assoc-equal assoc-equal)))))

(local (defthmd s03-the-terminal-cdf-clock-retains-the-receiver-and-installs-the-empty-parser-pair
  (let ((after (mv-nth 0 (acl2::ts-sample-clock rom sampled))))
    (implies (and (equal (acl2::tp-get :phase sampled) :cross) (equal (acl2::tp-get :row sampled) 511)
                  (natp (acl2::tp-get :prefix sampled)) (integerp (acl2::tp-get :row-data sampled))
                  (natp (acl2::tp-get :target sampled)) (natp (acl2::tp-get :selected sampled)))
      (and (equal (assoc-equal :rx after) (assoc-equal :rx sampled))
           (equal (assoc-equal :partial after) (cons :partial nil)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
                            (acl2::sampled sampled) (acl2::rom rom)))
           :in-theory (union-theories '(acl2::tp-reply acl2::ts-update
                                        s03-a-terminal-commit-field-update-keeps-the-other-reference-pairs
                                        mv-nth car-cons cdr-cons (:e endp) (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-released-terminal-reference-pin-saves-both-receiver-and-empty-parser-fields
  (let ((after (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (acl2::tp-get :phase sampled) :cross) (equal (acl2::tp-get :row sampled) 511)
                  (natp (acl2::tp-get :prefix sampled)) (integerp (acl2::tp-get :row-data sampled))
                  (natp (acl2::tp-get :target sampled)) (natp (acl2::tp-get :selected sampled)))
      (and (assoc-equal :rx after) (assoc-equal :partial after))))
  :hints (("Goal"
           :use ((:instance s03-the-terminal-cdf-clock-retains-the-receiver-and-installs-the-empty-parser-pair
                            (sampled
                             (acl2::ts-update
                              (list :partial (mv-nth 1 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                                (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled)))
                                    :wait (mv-nth 2 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled))
                                                             (acl2::tp-get :partial sampled) (acl2::tp-get :wait sampled))))
                              (acl2::tp-set :rx (acl2::tp-rx (cadr pins) (acl2::tp-get :rx sampled)) sampled)))))
           :in-theory (union-theories '(acl2::ts-cycle acl2::ts-update acl2::tp-get acl2::s03-sampled-reference-receives-clear-p
                                        acl2::s03-active-reference-dispatch-performs-the-sampler-clock-unless-clear-wins
                                        s03-a-terminal-commit-field-update-keeps-the-other-reference-pairs
                                        mv-nth car-cons cdr-cons (:e eql) (:e equal) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-critical-terminal-choice-fits-the-nine-bit-vocabulary
  (implies (and (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
                (equal (acl2::tp-get :phase sampled) :cross))
    (unsigned-byte-p 9 (if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                            (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                          511 (acl2::tp-get :selected sampled))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-active-sampler-state-p s03-sampler-numeric-registers-match-p
                                        member-equal (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-terminal-commit-appends-a-vocabulary-token-and-leaves-one-uncached-position
  (let ((extended (append tape (list token))))
    (implies (and (acl2::m5dp-token-list-p tape) (unsigned-byte-p 9 token) (<= (len tape) 128))
      (and (acl2::m5dp-token-list-p extended) (true-listp extended) (consp extended)
           (<= (len extended) 129) (< (len tape) (len extended)) (equal (nfix (len tape)) (len tape)))))
  :hints (("Goal" :induct (acl2::m5dp-token-list-p tape)
           :in-theory (enable acl2::m5dp-token-list-p append)))))

(local (defthmd s03-a-related-parked-reply-has-no-reference-plan-or-sampling-phase
  (implies (s03-related-parked-reply-state-p source ghost reference cursor rom)
    (and (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-related-parked-reply-state-p s03-sampled-parked-command-state-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((rom 'acl2::*s14-trained-rom*)
       (clock '(s03-observe-sampled-source-edge prior pins edge ghost))
       (cycle `(acl2::ts-cycle pins edge ,rom sampled))
       (source `(mv-nth 0 ,clock)) (owner `(mv-nth 2 ,clock)) (after `(mv-nth 0 ,cycle))
       (pre '(mv-nth 1 (s03-trained-work-edge prior pins)))
       (next-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                       (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (tape '(acl2::tp-get :tape sampled))
       (ram '(acl2::tp-get :ram sampled))
       (token '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled) (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                   511 (acl2::tp-get :selected sampled)))
       (base `((equal (car pins) 1) (bitp (cadr pins))
               (s03-related-active-sampler-state-p prior edge ghost sampled cursor)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)) 1)
               (true-listp ,tape) (acl2::m5dp-token-list-p ,tape)
               (s03-sampled-parked-core-safety-p prior)
               (acl2::m5d-agree acl2::*m5d-head-writes* ,ram (acl2::m5d-full-ram ,rom ,tape))
               (s03-idle-cache-matches-reference-p (len ,tape) prior ,ram))))
    `(defthmd stories260k-fit03-the-related-sampled-commit-restores-the-reusable-service-reply
       (implies (and ,@base)
         (s03-reusable-sampled-reply-p ,source ,owner ,after ,next-cursor ,rom))
       :hints (("Goal"
                :use (stories260k-fit03-the-released-last-sampler-clock-establishes-the-related-reply-and-reusable-cache
                      stories260k-fit03-the-related-last-sampling-clock-keeps-the-actual-parked-core-safe
                      (:instance s03-a-related-parked-reply-has-no-reference-plan-or-sampling-phase
                                 (source ,source) (ghost ,owner) (reference ,after) (cursor ,next-cursor) (rom ,rom))
                      s03-the-related-final-crossing-has-the-typed-reference-terminal-arguments
                      s03-the-critical-terminal-choice-fits-the-nine-bit-vocabulary
                      (:instance s03-the-terminal-commit-appends-a-vocabulary-token-and-leaves-one-uncached-position
                                 (tape ,tape) (token ,token))
                      (:instance s03-the-released-terminal-reference-pin-saves-both-receiver-and-empty-parser-fields
                                 (rom ,rom))
                      (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                 (acl2::pins pins) (acl2::edge edge) (acl2::rom ,rom) (acl2::sampled sampled))
                      (:instance s03-a-cleared-reference-parser-and-every-source-pending-word-satisfy-the-payload-invariant
                                 (saved ,source) (reference ,after)))
                :in-theory (union-theories '(s03-reusable-sampled-reply-p s03-reusable-sampled-parked-state-p
                                             s03-related-parked-reply-state-p s03-related-active-sampler-state-p
                                             s03-active-sampler-command-history-state-p
                                             acl2::s03-reference-settings-deadline-p acl2::s03-sampled-tape-capacity-p
                                             acl2::s03-sampled-tape-has-an-uncached-suffix-p
                                             s03-trained-work-edge (:e <) (:e nfix) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
