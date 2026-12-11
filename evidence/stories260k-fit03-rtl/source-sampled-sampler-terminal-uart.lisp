(in-package "SV")
(include-book "source-sampler-reference-terminal-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-packet-deadline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-completed-sample-takes-reply-priority-over-every-frame-except-clear
  (let ((reply (s03-reference-packet-command-effects packet length 0 1 1 winner)))
    (implies (not (acl2::s03-sampled-reference-clear-frame-p packet))
      (and (equal (nth 5 reply) 1)
           (equal (nth 6 reply) winner)
           (equal (nth 7 reply) #x81))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e endp) (:e zp) (:e binary-+)
                                        (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-bounded-service-tape-length-fits-the-reply-header
  (implies (<= (len tape) 128)
    (unsigned-byte-p 8 (len tape)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))


(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (clock `(s03-work-edge ,env))
       (pre `(mv-nth 1 ,clock))
       (post `(mv-nth 2 ,clock))
       (next `(mv-nth 0 ,clock))
       (configured `(mv-nth 1 (s03-configured-source-edge prior pins ,common)))
       (after `(s14-uart-ghost-next (s03-saved-transmitter prior) cursor
                  (s03-reference-transmit-word (s03-transmit-command ,pre))))
       (tx-next '(acl2::tp-get :tx (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
       (prefix '(acl2::tp-get :prefix sampled))
       (mass '(acl2::tp-get :row-data sampled))
       (target '(acl2::tp-get :target sampled))
       (choice `(if (acl2::ts-cdf-cross-p ,prefix ,mass ,target) 511 (acl2::tp-get :selected sampled)))
       (done `(s260-pin "done" ,pre))
       (winner `(s260-pin "winner" ,pre))
       (length '(len (acl2::tp-get :tape sampled)))
       (wait '(nth 5 (s03-saved-parser-and-counters prior)))
       (partial '(acl2::tp-get :partial sampled))
       (ref-wait '(acl2::tp-get :wait sampled))
       (packet `(mv-nth 0 (acl2::ts-parse (nth 6 (acl2::tp-get :rx sampled)) ,partial ,ref-wait)))
       (actions `(s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* ,pre)))
       (base `((equal (car pins) 1)
               (s03-active-sampler-command-history-state-p prior edge sampled cursor)
               (not (acl2::s03-sampled-reference-receives-clear-p sampled))
               (s03-cdf-physical-fields-match-reference-p ,pre sampled)
               (equal (s260-pin '("sampler" . "phase") ,pre) 9)
               (equal (s260-pin '("sampler" . "row") ,pre) 511)
               (equal (s260-pin "rst_n" ,pre) 1)
               (equal (s260-pin "clear" ,pre) 0)
               (equal (s260-pin "score_write" ,pre) 0)
               (equal (s260-pin "sample_busy" ,pre) 1)
               (equal (s260-pin "core_busy" ,pre) 0)))
       (last `((equal ,done 1) (equal ,winner ,choice) (unsigned-byte-p 9 ,choice)))
       (header `((s03-physical-packet-header-state-p ,configured ,partial ,wait ,length 0 1 1 ,choice)
                 (implies (equal (cadr ,partial) 3) (equal ,wait ,ref-wait)))))
    `(progn
       (local (defthmd s03-the-last-related-cdf-contact-reports-the-terminal-token
         (implies (and ,@base) (and ,@last))
         :hints (("Goal"
                  :use ((:instance s03-live-cdf-clock-reports-done-only-on-row-511-and-selects-the-interval-token
                                   (env ,env))
                        (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts (pre ,pre)))
                  :in-theory (union-theories '(s03-cdf-physical-fields-match-reference-p (:e unsigned-byte-p) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-live-terminal-cdf-clock-has-a-defined-header-at-the-measured-wait
         (implies (and ,@base ,@last) (and ,@header))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-command-header-follows-from-related-defined-parser-fields-and-measured-controls
                                   (common ,common) (reference sampled) (core-busy 0) (sample-busy 1)
                                   (done 1) (winner ,choice))
                        (:instance s03-a-bounded-service-tape-length-fits-the-reply-header
                                   (tape (acl2::tp-get :tape sampled)))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (common ,common) (tx nil))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths '("rst_n" "core_busy" "sample_busy" "done" "winner"))))
                  :in-theory (union-theories '(s03-configured-source-edge s03-active-sampler-command-history-state-p
                                               acl2::s03-reference-settings-deadline-p
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e endp) (:e svar) (:e bitp) (:e equal)
                                               (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-terminal-parser-routes-the-reference-token-to-the-actual-uart
         (implies (and ,@base ,@last ,@header)
           (and (equal (nth 5 ,actions) 1)
                (equal (nth 6 ,actions) ,choice)
                (equal (nth 7 ,actions) #x81)))
         :hints (("Goal"
                  :use ((:instance s03-the-physical-packet-clock-matches-reference-actions-with-the-wait-invariant-only-for-settings
                                   (common ,common) (partial ,partial) (physical-wait ,wait) (reference-wait ,ref-wait)
                                   (length ,length) (core-busy 0) (sampler-busy 1) (done 1) (winner ,choice))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (env ,env) (paths *s03-packet-output-paths*))
                        (:instance s03-a-completed-sample-takes-reply-priority-over-every-frame-except-clear
                                   (packet ,packet) (length ,length) (winner ,choice)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-active-sampler-command-history-state-p
                                               s03-service-command-state-matches-reference-p
                                               acl2::s03-sampled-reference-receives-clear-p (:e s03-known-measured-paths-p))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-a-related-terminal-crossing-starts-the-correct-uart-reply-even-when-wait-is-irrelevant
         (implies (and ,@base)
           (and (s03-saved-transmit-state-matches-reference-p ,next ,after ,tx-next)
                (equal (s260-pin "uart_tx" ,post) (acl2::tp-tx-pin ,tx-next))))
         :hints (("Goal"
                  :use (s03-the-last-related-cdf-contact-reports-the-terminal-token
                        s03-the-live-terminal-cdf-clock-has-a-defined-header-at-the-measured-wait
                        s03-the-terminal-parser-routes-the-reference-token-to-the-actual-uart
                        (:instance s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
                                   (common ,common))
                        (:instance acl2::s03-the-released-reference-terminal-pin-clock-starts-the-token-frame-and-saves-the-new-state
                                   (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::sampled sampled)))
                  :in-theory (union-theories '(s03-active-sampler-command-history-state-p
                                               s03-cdf-physical-fields-match-reference-p
                                               unsigned-byte-p integer-range-p natp (:e bitp) (:e expt) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
