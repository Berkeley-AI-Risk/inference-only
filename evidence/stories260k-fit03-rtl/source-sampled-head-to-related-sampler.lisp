(in-package "SV")
(include-book "source-sampled-head-timing-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-parked-engines"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-head-owner-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-history-state-projections"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-sampler-related-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-head-clock-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-related-sampled-head-entry-p (prior edge ghost sampled cursor pos ram)
  (let* ((rom (acl2::stories260k-fixed-rom))
         (tape (acl2::tp-get :tape sampled))
         (normalized (acl2::tp-run-plan (acl2::tp-rms :final :x 64 0 pos) ram rom tape)))
    (and (natp edge) (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
         (equal (s03-core-saved-fault prior) 0) (equal (car (s03-service-sampler-state prior)) 0)
         (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
         (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
         (equal (car ghost) (acl2::tp-get :owner sampled))
         (s03-head-command-state-p prior sampled cursor)
         (s03-physical-normalization-matches-reference-p prior normalized tape)
         (equal (acl2::tp-get :ram sampled) normalized)
         (acl2::s03-reference-logit-clear-pin-state-p rom pos sampled)
         (equal (acl2::tp-get :index sampled) 0) (equal (acl2::tp-get :age sampled) 0))))

(make-event
  (b* ((head '(append clear macs))
       (rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (source `(s03-service-state-after-pins ,head prior ,common))
       (reference `(acl2::s03-sampled-reference-after-pins ,head edge ,rom sampled))
       (history `(s03-source-and-reference-state-after-clocks ,head prior edge ghost ,rom sampled))
       (after `(cadddr (s03-run-active-sampler-command-history ,head prior edge ,rom sampled cursor)))
       (base `((s03-related-sampled-head-entry-p prior edge ghost sampled cursor pos ram)
               (true-listp clear) (true-listp macs) (acl2::tp-pins-p ,head)
               (equal (len clear) 4096) (equal (len macs) 262144)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,head edge ,rom sampled))))
    `(progn
       (local (defthmd s03-the-full-head-observation-keeps-the-reference-request-number-at-the-sampler-boundary
         (implies (and ,@base)
           (equal (car (caddr ,history)) (acl2::tp-get :owner ,reference)))
         :hints (("Goal"
                  :use (stories260k-fit03-a-complete-related-binary-head-releases-every-real-clock-and-preserves-the-command-relation
                        (:instance stories260k-fit03-every-released-binary-head-prefix-keeps-the-actual-observer-request-owner
                                   (pins ,head) (rom ,rom) (reference sampled))
                        (:instance acl2::s03-the-complete-released-reference-head-is-live-from-clear-entry-through-the-last-mac-clock
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::pos pos))
                        (:instance acl2::s03-every-live-reference-head-prefix-keeps-the-request-tape-and-generator-fields
                                   (acl2::pins ,head) (acl2::edge edge) (acl2::rom ,rom) (acl2::s sampled)
                                   (acl2::field :owner)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p acl2::len-of-append
                                               (:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                               (:e binary-+) (:e member-equal) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-related-head-enters-the-complete-active-sampler-relation
         (implies (and ,@base)
           (and (s03-related-active-sampler-state-p (car ,history) (cadr ,history) (caddr ,history) (cadddr ,history) ,after)
                (equal (cadr ,history) (+ edge 266240))
                (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state ,source)) 3138)))
         :hints (("Goal"
                  :use (s03-the-full-head-observation-keeps-the-reference-request-number-at-the-sampler-boundary
                        stories260k-fit03-the-complete-related-head-reaches-the-matching-seeded-sampler-with-a-3138-clock-budget
                        stories260k-fit03-the-complete-related-head-parks-the-three-physical-engine-busy-registers
                        (:instance s03-the-observed-history-exposes-the-real-source-state-edge-and-reference-after-the-same-pins
                                   (pins ,head) (rom ,rom) (reference sampled))
                        (:instance acl2::s03-the-completed-released-reference-head-leaves-no-active-plan-and-no-reply
                                   (acl2::clear clear) (acl2::macs macs) (acl2::edge edge) (acl2::rom ,rom)
                                   (acl2::s sampled) (acl2::pos pos)))
                  :in-theory (union-theories '(s03-related-sampled-head-entry-p s03-related-active-sampler-state-p
                                               s03-active-sampler-command-history-state-p s03-head-command-state-p
                                               acl2::len-of-append natp car-cons (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
