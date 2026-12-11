(in-package "SV")
(include-book "source-sampled-sampler-terminal-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-saved-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-input-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-saved-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-related-terminal-tape-length-is-a-legal-saved-counter
  (implies (and (s03-service-command-state-matches-reference-p prior sampled)
                (<= (len (acl2::tp-get :tape sampled)) 128)
                (unsigned-byte-p 8 (nfix (acl2::tp-get :cached sampled))))
    (and (unsigned-byte-p 8 (len (acl2::tp-get :tape sampled)))
         (unsigned-byte-p 8 (nth 6 (s03-saved-parser-and-counters prior)))
         (unsigned-byte-p 8 (nth 7 (s03-saved-parser-and-counters prior)))))
  :hints (("Goal"
           :in-theory (enable s03-service-command-state-matches-reference-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-a-completed-uncancelled-sample-asserts-the-reference-response
  (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
    (equal (nth 5 (s03-reference-packet-command-effects packet length 0 1 1 winner)) 1))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-packet-response-and-clear-flags-are-the-actual-parser-contacts
  (let ((effects (s03-measured-paths *s03-packet-output-paths* pre)))
    (and (equal (nth 5 (s03-packet-observable-effects effects)) (s260-pin "respond" pre))
         (equal (nth 1 effects) (s260-pin "clear" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observable-effects s03-measured-paths s260-pin
                                        nth take binary-append car-cons cdr-cons
                                        (:e endp) (:e svar) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-zero-parser-index-is-related-to-a-fresh-packet-prefix
  (implies (equal (nth 0 (s03-saved-parser-and-counters saved)) 0)
    (s03-saved-parser-matches-reference-p saved nil 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-saved-parser-matches-reference-p
                                        s03-parser-prefix-matches-registers-p (:e s03-parser-prefix-p)
                                        (:e len) (:e car) (:e cdr) (:e consp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (cfg `(s03-configured-source-edge prior pins ,common))
       (configured `(mv-nth 1 ,cfg))
       (next `(mv-nth 0 ,cfg))
       (saved '(s03-service-sampler-state prior))
       (count '(len (acl2::tp-get :tape sampled)))
       (choice '(if (acl2::ts-cdf-cross-p (acl2::tp-get :prefix sampled)
                      (acl2::tp-get :row-data sampled) (acl2::tp-get :target sampled))
                   511 (acl2::tp-get :selected sampled)))
       (partial '(acl2::tp-get :partial sampled))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (ref-wait '(acl2::tp-get :wait sampled))
       (packet `(mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled)) ,partial ,ref-wait)))
       (base `((equal (car pins) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (equal (s03-saved-local-sampler-clock-budget ,saved) 1)
               (s03-physical-core-engines-are-parked-p prior)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-sampler-numeric-registers-match-p ,saved sampled)))
       (controls `((equal (s260-pin "rst_n" ,configured) 1)
                   (equal (s260-pin "clear" ,configured) 0)
                   (equal (s260-pin "core_busy" ,configured) 0)
                   (equal (s260-pin "sample_busy" ,configured) 1)
                   (equal (s260-pin "done" ,configured) 1)
                   (equal (s260-pin "winner" ,configured) ,choice)
                   (unsigned-byte-p 9 ,choice)
                   (equal (s260-pin "length" ,configured) ,count)))
       (header `((s03-physical-packet-header-state-p ,configured ,partial ,wait ,count 0 1 1 ,choice)
                 (implies (equal (cadr ,partial) 3) (equal ,wait ,ref-wait))
                 (s03-parser-inputs-defined-at-clock-p ,configured))))
    `(progn
       (local (defthmd s03-the-related-terminal-crossing-presents-defined-control-values-to-the-parser
         (implies (and ,@base) (and ,@controls))
         :hints (("Goal"
                  :use (stories260k-fit03-the-related-last-sampling-pin-establishes-the-physical-terminal-controls
                        (:instance s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token (env ,env))
                        (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts (pre ,pre))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths '("rst_n" "clear" "core_busy" "sample_busy" "done" "winner" "length"))))
                  :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p s03-configured-source-edge
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e s03-known-measured-paths-p) (:e endp) (:e svar) (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-terminal-parser-header-is-related-and-its-input-words-are-defined
         (implies (and ,@base ,@controls) (and ,@header))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                                   (common ,common) (reference sampled) (core-busy 0) (sample-busy 1)
                                   (done 1) (winner ,choice))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (common ,common) (tx nil))
                        s03-a-related-terminal-tape-length-is-a-legal-saved-counter
                        (:instance s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
                                   (common ,common) (tx nil)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-service-command-state-matches-reference-p
                                               acl2::s03-reference-settings-deadline-p s260-pin (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-actual-terminal-parser-response-starts-the-fresh-prefix
         (implies (and ,@base ,@controls ,@header)
           (equal (s260-pin "respond" ,configured) 1))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                                   (common ,common) (partial ,partial) (physical-wait ,wait) (reference-wait ,ref-wait)
                                   (length ,count) (core-busy 0) (sampler-busy 1) (done 1) (winner ,choice))
                        (:instance s03-a-completed-uncancelled-sample-asserts-the-reference-response
                                   (packet ,packet) (winner ,choice) (length ,count))
                        (:instance s03-the-packet-response-and-clear-flags-are-the-actual-parser-contacts
                                   (pre ,configured)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-service-command-state-matches-reference-p
                                               acl2::s03-sampled-reference-receives-clear-p)
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-terminal-reply-starts-with-a-fresh-parser-and-the-extended-tape-counters
         (implies (and ,@base)
           (and (s03-saved-parser-fields-defined-p ,next)
                (equal (nth 0 (s03-saved-parser-and-counters ,next)) 0)
                (s03-saved-parser-matches-reference-p ,next nil 0)
                (equal (nth 6 (s03-saved-parser-and-counters ,next)) (1+ ,count))
                (equal (nth 7 (s03-saved-parser-and-counters ,next)) ,count)))
         :hints (("Goal"
                  :use (s03-the-related-terminal-crossing-presents-defined-control-values-to-the-parser
                        s03-the-terminal-parser-header-is-related-and-its-input-words-are-defined
                        s03-the-actual-terminal-parser-response-starts-the-fresh-prefix
                        (:instance s03-the-packet-response-and-clear-flags-are-the-actual-parser-contacts (pre ,configured))
                        (:instance s03-the-clocked-source-parser-keeps-defined-saved-fields-and-clears-the-index-during-replies
                                   (common ,common))
                        (:instance s03-a-zero-parser-index-is-related-to-a-fresh-packet-prefix (saved ,next))
                        (:instance s03-the-next-saved-tape-counts-follow-the-physical-reset-clear-done-and-append-contacts
                                   (common ,common)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p s03-reference-tape-counter-clock
                                               car-cons cdr-cons cons-equal (:e binary-+) (:e <) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
