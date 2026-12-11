(in-package "SV")
(include-book "source-sampled-head-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-live-pin-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-full-head-live-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-head-command-history-uses-the-actual-reference-clock-state
  (equal (caddr (s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor))
         (acl2::s03-sampled-reference-after-pins pins edge rom reference))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor)
           :in-theory (set-difference-theories
                        (union-theories '(s03-run-active-sampler-command-history
                                          acl2::s03-sampled-reference-after-pins endp atom car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth)))
          ("Subgoal *1/2"
           :expand ((s03-run-active-sampler-command-history pins prior edge rom reference tx-cursor)
                    (acl2::s03-sampled-reference-after-pins pins edge rom reference))))))

(make-event
  (b* ((head '(append clear macs))
       (rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (work `(s03-run-measured-head-score-clocks ,head prior ,common))
       (command `(s03-run-active-sampler-command-history ,head prior edge ,rom sampled cursor))
       (source `(s03-service-state-after-pins ,head prior ,common))
       (reference `(acl2::s03-sampled-reference-after-pins ,head edge ,rom sampled))
       (base `((natp edge) (acl2::tp-pins-p ,head) (equal (len clear) 4096) (equal (len macs) 262144)
               (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
               (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
               (s03-head-command-state-p prior sampled cursor)
               (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
               (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))))
    `(defthmd stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
       (implies (and ,@base)
         (and (mv-nth 2 ,work)
              (s03-head-command-state-p ,source ,reference (cadddr ,command))
              (equal (s03-head-saved-cursor ,source) '(0 99 0 0 0 0))
              (equal (s03-core-saved-fault ,source) 0)))
       :hints (("Goal"
                :use ((:instance acl2::s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
                                 (acl2::clear clear) (acl2::macs macs) (acl2::edge edge) (acl2::rom ,rom)
                                 (acl2::s sampled) (acl2::pos pos))
                      (:instance stories260k-fit03-every-related-live-head-prefix-releases-each-source-clock-and-preserves-the-command-state
                                 (pins ,head) (reference sampled) (tx-cursor cursor))
                      (:instance stories260k-fit03-released-head-observation-prefixes-within-budget-reach-the-actual-saved-state
                                 (pins ,head) (common ,common))
                      (:instance stories260k-fit03-the-entire-released-logit-head-emits-all-512-score-indices-in-order
                                 (pins ,head) (common ,common))
                      (:instance s03-the-head-command-history-uses-the-actual-reference-clock-state
                                 (pins ,head) (rom ,rom) (reference sampled) (tx-cursor cursor)))
                :in-theory (union-theories '(acl2::len-of-append (:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                             (:e binary-+) (:e <) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
