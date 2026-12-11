(in-package "SV")
(include-book "source-sampled-pre-head-related-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-issue-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-service-to-hold-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-exponential-live-invariant"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-related-issue-header-terms (source pin reference common)
  (b* ((pre `(mv-nth 1 (s03-configured-source-edge ,source ,pin ,common)))
       (partial `(acl2::tp-get :partial ,reference))
       (wait `(s260-pin "wait_clocks" ,pre)))
    `((s03-physical-packet-header-state-p ,pre ,partial ,wait (len (acl2::tp-get :tape ,reference)) 1 0 0 0)
      (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait ,reference)))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (fetch-work `(s03-work-edge (s03-source-edge-environment prior fetch-pin ,common)))
       (fetched `(mv-nth 0 ,fetch-work))
       (waited `(mv-nth 0 (s03-work-edge (s03-source-edge-environment ,fetched wait-pin ,common))))
       (ref-fetch `(mv-nth 0 (acl2::ts-cycle fetch-pin edge ,rom sampled)))
       (ref-wait `(mv-nth 0 (acl2::ts-cycle wait-pin (1+ edge) ,rom ,ref-fetch)))
       (fetch-frame `(s03-sampled-hold-frame-step fetch-pin ,frame))
       (wait-frame `(s03-sampled-hold-frame-step wait-pin ,fetch-frame))
       (pins '(list fetch-pin wait-pin issue-pin))
       (result `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (code '(car (s14-progress-decode pc pos)))
       (idle `(s03-iterative-engine-saved (if (equal ,code 11) :root :divider) prior))
       (fetch-header (s03-related-issue-header-terms 'prior 'fetch-pin 'sampled common))
       (wait-header (s03-related-issue-header-terms fetched 'wait-pin ref-fetch common))
       (issue-header (s03-related-issue-header-terms waited 'issue-pin ref-wait common))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame (list 1 0 pc 0 i j k ell pos limit) tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (finish `(s03-matched-sampled-hold-frame-p ,result (list 1 0 pc 3 i j k ell pos limit) tail marks ,idle)))
    `(progn
       (local (defthmd s03-three-binary-released-pins-provide-each-actual-reset-and-clear-decision
         (implies (and ,@base)
           (and (acl2::tp-pins-p (list fetch-pin wait-pin))
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p (list fetch-pin wait-pin) edge ,rom sampled)
                (equal (car fetch-pin) 1) (bitp (cadr fetch-pin))
                (equal (car wait-pin) 1) (bitp (cadr wait-pin))
                (equal (car issue-pin) 1) (bitp (cadr issue-pin))
                (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref-fetch))
                (not (acl2::s03-sampled-reference-receives-clear-p ,ref-wait))))
         :hints (("Goal"
                  :in-theory (union-theories '(acl2::tp-pins-p acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                               car-cons cdr-cons endp acl2::fold-consts-in-+ (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-first-two-pre-head-intake-frames-use-the-measured-source-and-reference-successors
         (implies (natp edge)
           (and (equal (car ,fetch-frame) ,fetched)
                (equal (cadddr ,fetch-frame) ,ref-fetch)
                (equal (car ,wait-frame) ,waited)
                (equal (cadddr ,wait-frame) ,ref-wait)))
         :hints (("Goal"
                  :use ((:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (frame ,frame) (pin fetch-pin))
                        (:instance s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                                   (frame ,fetch-frame) (pin wait-pin)))
                  :in-theory (union-theories '(s03-trained-work-edge natp nfix car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-pre-head-intake-entry-has-the-starting-service-premises
         (implies (and ,@base)
           (and (natp edge)
                (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
                (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
                (equal (car ghost) (acl2::tp-get :owner sampled))
                (not (acl2::tp-get :tx sampled))
                (s14-rxp (s03-receiver-state prior))
                (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
                (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)))
         :hints (("Goal"
                  :in-theory (union-theories '(s03-matched-pre-issue-intake-frame-p s03-working-hold-command-frame-p
                                               s03-service-command-state-matches-reference-p car-cons cdr-cons)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-fetch-wait-pins-derive-the-two-actual-headers-and-release-the-core
         (implies (and ,@base)
           (and ,@fetch-header ,@wait-header
                (s03-released-direct-fetch-state-p prior fetch-pin sampled greedy tail shadow dirty marks pc i j k ell pos limit)))
         :hints (("Goal"
                  :use (s03-three-binary-released-pins-provide-each-actual-reset-and-clear-decision
                        (:instance s03-a-related-released-intake-pair-derives-both-parser-headers-and-the-measured-fetch-release
                                   (frame ,frame)))
                  :in-theory (union-theories '(car-cons cdr-cons) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-third-intake-pin-derives-the-issue-header-and-command-successor
         (implies (and ,@base)
           (and ,@issue-header (s03-working-hold-command-frame-p ,result)))
         :hints (("Goal"
                  :use (s03-three-binary-released-pins-provide-each-actual-reset-and-clear-decision
                        s03-the-related-pre-head-intake-entry-has-the-starting-service-premises
                        s03-the-first-two-pre-head-intake-frames-use-the-measured-source-and-reference-successors
                        (:instance stories260k-fit03-two-binary-released-intake-pins-match-the-records-and-establish-the-complete-issue-frame
                                   (frame ,frame))
                        (:instance stories260k-fit03-a-related-released-issue-clock-derives-the-parser-header-and-preserves-the-command-frame
                                   (frame ,wait-frame) (pin issue-pin)))
                  :expand ((s03-sampled-hold-frame-after-pins ,pins ,frame)
                           (s03-sampled-hold-frame-after-pins (list wait-pin issue-pin) ,fetch-frame)
                           (s03-sampled-hold-frame-after-pins (list issue-pin) ,wait-frame)
                           (:free (state) (s03-sampled-hold-frame-after-pins nil state)))
                  :in-theory (union-theories '(endp car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-released-intake-and-issue-prefix-matches-the-records-and-enters-the-hold-frame
         (implies (and ,@base (s03-saved-exponential-response-is-safe-p prior))
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,result) ,finish))
         :hints (("Goal"
                  :use (s03-three-binary-released-pins-provide-each-actual-reset-and-clear-decision
                        s03-the-related-pre-head-intake-entry-has-the-starting-service-premises
                        s03-the-related-fetch-wait-pins-derive-the-two-actual-headers-and-release-the-core
                        s03-the-related-third-intake-pin-derives-the-issue-header-and-command-successor
                        (:instance s03-saved-exponential-response-is-safe-p-necc (source prior) (pins fetch-pin))
                        (:instance stories260k-fit03-the-three-intake-and-issue-pins-start-the-exact-matched-hold-frame
                                   (fetch-winner 0) (wait-winner 0) (issue-winner 0)
                                   (fetch-physical-wait (s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge prior fetch-pin ,common))))
                                   (wait-physical-wait (s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge ,fetched wait-pin ,common))))
                                   (issue-physical-wait (s260-pin "wait_clocks" (mv-nth 1 (s03-configured-source-edge ,waited issue-pin ,common))))))
                  :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
