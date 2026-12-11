(in-package "SV")
(include-book "source-sampled-clear-parked-reply-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-prefix-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-released-clear-has-a-natural-successor-edge
  (implies (natp edge) (natp (1+ edge)))))

(local (defthmd s03-normalizing-reply-wait-preserves-the-associated-transmit-field
  (equal (acl2::tp-get :tx (acl2::tp-set :wait value reference))
         (acl2::tp-get :tx reference))
  :hints (("Goal" :induct (acl2::put-assoc-equal :wait value reference)
           :in-theory (enable acl2::tp-get acl2::tp-set acl2::put-assoc-equal acl2::assoc-equal)))))

(local (defthmd s03-a-wait-update-leaves-other-reply-field-pairs-visible
  (equal (assoc-equal key (acl2::tp-set field value reference))
         (if (equal key field) (cons field value) (assoc-equal key reference)))
  :hints (("Goal" :induct (acl2::put-assoc-equal field value reference)
           :in-theory (enable acl2::tp-set acl2::put-assoc-equal acl2::assoc-equal)))))

(local (defthmd s03-during-a-released-reply-the-actual-successor-keeps-the-wait-and-parser-pair
  (b* (((mv after & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (equal (car pin) 1) (acl2::tp-get :tx reference) (assoc-equal :partial reference))
      (and (assoc-equal :rx after) (assoc-equal :partial after)
           (equal (acl2::tp-get :wait after) (acl2::tp-get :wait reference)))))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-cycle acl2::tp-get s03-a-wait-update-leaves-other-reply-field-pairs-visible)
                           (acl2::tp-set acl2::ts-parse acl2::ts-dispatch acl2::tp-tx-advance acl2::tp-rx))
           :do-not-induct t))))

(local (defthmd s03-normalizing-the-wait-field-keeps-the-same-released-reply-prefix
  (implies (and (assoc-equal :rx reference) (assoc-equal :partial reference))
    (equal (s03-reference-released-reply-prefix-p pins edge rom (acl2::tp-set :wait (nfix (acl2::tp-get :wait reference)) reference))
           (s03-reference-released-reply-prefix-p pins edge rom reference)))
  :hints (("Goal"
           :induct (s03-reference-released-reply-prefix-p pins edge rom reference)
           :expand ((s03-reference-released-reply-prefix-p pins edge rom reference)
                    (s03-reference-released-reply-prefix-p pins edge rom
                      (acl2::tp-set :wait (nfix (acl2::tp-get :wait reference)) reference)))
           :in-theory (union-theories '((:induction s03-reference-released-reply-prefix-p)
                                        s03-normalizing-reply-wait-preserves-the-associated-transmit-field
                                        acl2::s03-normalizing-the-reference-wait-word-preserves-the-cycle-and-only-normalizes-a-reply-successor
                                        s03-during-a-released-reply-the-actual-successor-keeps-the-wait-and-parser-pair
                                        mv-nth car-cons cdr-cons endp (:e equal) (:e eql))
                                      (theory 'minimal-theory))))))

(make-event
  (b* ((obs '(s03-observe-sampled-source-edge prior pin edge ghost))
       (cycle '(acl2::ts-cycle pin edge rom reference))
       (after `(mv-nth 0 ,obs)) (after-owner `(mv-nth 2 ,obs)) (ref `(mv-nth 0 ,cycle))
       (normalized `(acl2::tp-set :wait 0 ,ref))
       (cursor-after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                        (s03-reference-transmit-word (s03-transmit-command (mv-nth 1 (s03-trained-work-edge prior pin))))))
       (prefix '(list pin))
       (history '(cons pin reply-pins))
       (records `(s03-observed-sampled-source-trace reply-pins ,after (1+ edge) ,after-owner))
       (base `((s03-related-active-clear-entry-p prior reference cursor)
               (acl2::tp-pins-p ,prefix) (equal (car pin) 1) (natp edge)
               (acl2::s03-sampled-reference-receives-clear-p reference)
               (acl2::tp-pins-p reply-pins)
               (s03-reference-released-reply-prefix-p reply-pins (1+ edge) rom ,ref))))
    `(progn
       (local (defthmd s03-the-actual-cleared-reference-state-matches-each-released-reply-record
         (implies (and ,@base)
           (acl2::ts-matches reply-pins ,records (1+ edge) rom ,ref))
         :hints (("Goal"
                  :use (s03-a-released-clear-has-a-natural-successor-edge
                        stories260k-fit03-a-related-active-clear-matches-the-record-and-enters-the-parked-reply-relation
                        (:instance s03-normalizing-the-wait-field-keeps-the-same-released-reply-prefix
                                   (pins reply-pins) (edge (1+ edge)) (reference ,ref))
                        (:instance stories260k-fit03-every-released-related-reply-prefix-matches-the-actual-records-and-preserves-the-parked-state
                                   (pins reply-pins) (prior ,after) (edge (1+ edge)) (ghost ,after-owner)
                                   (reference ,normalized) (cursor ,cursor-after))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history reply-pins) (prior ,after) (edge (1+ edge)) (ghost ,after-owner) (reference ,normalized))
                        (:instance acl2::s03-normalizing-an-empty-reference-wait-preserves-every-observed-service-history
                                   (acl2::pins reply-pins) (acl2::records ,records) (acl2::edge (1+ edge))
                                   (acl2::rom rom) (acl2::reference ,ref)))
                  :in-theory (union-theories '(acl2::tp-pins-p natp endp car-cons cdr-cons
                                               (:e len) (:e bitp) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-clear-and-any-released-part-of-its-reply-match-all-actual-service-records
         (implies (and ,@base)
           (acl2::ts-matches ,history (s03-observed-sampled-source-trace ,history prior edge ghost) edge rom reference))
         :hints (("Goal"
                  :use (s03-a-released-clear-has-a-natural-successor-edge
                        s03-the-actual-cleared-reference-state-matches-each-released-reply-record
                        stories260k-fit03-a-related-active-clear-matches-the-record-and-enters-the-parked-reply-relation
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history reply-pins) (prior ,after) (edge (1+ edge)) (ghost ,after-owner) (reference ,ref))
                        (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                                   (source prior) (prefix ,prefix) (suffix reply-pins))
                        (:instance s03-clock-agreement-is-equivalent-to-the-public-fit03-matching-predicate
                                   (history ,history)))
                  :expand ((s03-source-and-reference-clocks-agree-p ,prefix prior edge ghost rom reference)
                           (s03-source-and-reference-state-after-clocks ,prefix prior edge ghost rom reference)
                           (:free (source at owner ref) (s03-source-and-reference-state-after-clocks nil source at owner rom ref))
                           (:free (source at owner ref) (s03-source-and-reference-clocks-agree-p nil source at owner rom ref)))
                  :in-theory (union-theories '(acl2::tp-pins-p natp nfix binary-append endp car-cons cdr-cons
                                               (:e len) (:e bitp) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
