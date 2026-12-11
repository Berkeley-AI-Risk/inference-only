(in-package "SV")
(include-book "source-sampled-clear-independent-of-completion"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-header"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-clear-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-clear-equation-reads-only-the-parser-and-receiver-contacts
  (not (intersectp-equal '("wait_clocks" "length" "core_busy" "sample_busy" "done" "winner")
                         (svex-vars *s03-clear-packet-equation*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e svex-vars) (:e intersectp-equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-selected-clear-observation-is-the-evaluated-clear-equation
  (equal (nth 1 (s03-packet-observed-control-values inputs))
         (svex-eval *s03-clear-packet-equation* (pairlis$ *s03-packet-inputs* inputs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values nth svexlist-eval-of-cons
                                        car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-clear-is-unchanged-by-the-unneeded-packet-tail-words
  (let ((header (list rst valid sending index opcode lo hi crc rx)))
    (equal (nth 1 (s03-packet-observed-control-values
                    (append header (list wait length core-busy sample-busy done winner))))
           (nth 1 (s03-packet-observed-control-values (append header '(0 0 0 0 0 0))))))
  :hints (("Goal"
           :use (s03-the-clear-equation-reads-only-the-parser-and-receiver-contacts
                 (:instance svex-eval-when-envs-agree
                            (x *s03-clear-packet-equation*)
                            (env1 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx wait length core-busy sample-busy done winner)))
                            (env2 (pairlis$ *s03-packet-inputs*
                                     (list rst valid sending index opcode lo hi crc rx 0 0 0 0 0 0)))))
           :in-theory (e/d (s03-the-selected-clear-observation-is-the-evaluated-clear-equation
                            svex-envs-agree-by-witness svex-env-lookup-of-cons-split
                            pairlis$ append intersectp-equal (:e svar-p) (:e svarlist-fix) (:e svar-fix))
                           (svex-vars svexlist-eval svex-eval svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-packet-observable-effects-keep-the-clear-bit
  (equal (nth 1 (s03-packet-observable-effects out)) (nth 1 out))
  :hints (("Goal"
           :in-theory (enable s03-packet-observable-effects acl2::nth-of-append acl2::nth-of-take)
           :do-not-induct t))))

(local (defthmd s03-reference-clear-is-independent-of-a-parser-timeout-counter
  (equal (acl2::s03-sampled-reference-clear-frame-p (mv-nth 0 (acl2::ts-parse byte partial wait)))
         (acl2::s03-sampled-reference-clear-frame-p (mv-nth 0 (acl2::ts-parse byte partial 0))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-parse acl2::s03-sampled-reference-clear-frame-p
                                        acl2::tp-kind acl2::tp-token
                                        car-cons cdr-cons (:e eq) (:e eql) (:e equal)
                                        (:e nth) (:e zp) (:e binary-+) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-normalized-packet-cut-is-the-generic-checked-packet-interface
  (equal (s03-packet-observed-control-values (list 1 valid 0 index opcode lo hi crc rx 0 0 0 0 0 0))
         (s03-packet-interface 1 valid 0 index opcode lo hi crc rx 0 0 0 0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values s03-packet-interface)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-packet-without-a-valid-byte-cannot-clear
  (equal (nth 1 (s03-packet-controls 1 0 0 index opcode lo hi crc rx 0 0 0 0 0 0))
         (nth 1 (s03-packet-controls 1 0 0 index opcode lo hi crc nil 0 0 0 0 0 0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-controls nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e eql))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-packet-clear-output-is-the-dispatch-clear-test
  (equal (nth 1 (s03-reference-packet-command-effects packet 0 0 0 0 0))
         (if (acl2::s03-sampled-reference-clear-frame-p packet) 1 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-packet-command-effects
                                        acl2::s03-sampled-reference-clear-frame-p
                                        nth car-cons cdr-cons (:e zp) (:e binary-+) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-typed-released-packet-cut-has-the-reference-clear-bit-for-arbitrary-tail-words
  (implies (and (bitp valid) (unsigned-byte-p 8 rx)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc))
    (equal (nth 1 (s03-packet-observed-control-values
                    (list 1 valid 0 index opcode lo hi crc rx actual-wait length core-busy sample-busy done winner)))
           (if (acl2::s03-sampled-reference-clear-frame-p
                 (mv-nth 0 (acl2::ts-parse (if (equal valid 1) rx nil) partial wait))) 1 0)))
  :hints (("Goal"
           :use (s03-a-packet-without-a-valid-byte-cannot-clear
                 (:instance s03-clear-is-unchanged-by-the-unneeded-packet-tail-words
                            (rst 1) (sending 0) (wait actual-wait))
                 (:instance stories260k-fit03-source-packet-cut-controls
                            (rst 1) (sending 0) (wait 0) (length 0)
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance stories260k-fit03-on-a-released-parser-clock-the-command-cut-and-reference-frame-select-the-same-observable-effects
                            (byte (if (equal valid 1) rx nil)) (wait 0) (length 0)
                            (core-busy 0) (sampler-busy 0) (done 0) (winner 0))
                 (:instance s03-reference-clear-is-independent-of-a-parser-timeout-counter
                            (byte (if (equal valid 1) rx nil)))
                 (:instance s03-packet-observable-effects-keep-the-clear-bit
                            (out (s03-packet-controls 1 valid 0 index opcode lo hi crc (if (equal valid 1) rx nil)
                                                       0 0 0 0 0 0))))
           :cases ((equal valid 1))
           :in-theory (union-theories '(s03-the-normalized-packet-cut-is-the-generic-checked-packet-interface
                                        s03-the-reference-packet-clear-output-is-the-dispatch-clear-test
                                        binary-append car-cons cdr-cons (:e endp) (:e equal)
                                        bitp (:e eql) (:e unsigned-byte-p) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-clear-parser-vector-uses-the-measured-receiver-and-saved-header-contact-order
  (let ((cut (s03-measured-paths *s03-packet-inputs* pre))
        (saved (s03-measured-paths *s03-parser-and-counter-paths* pre))
        (rx (s03-measured-paths '("rx_valid" "rx_byte") pre)))
    (equal cut (list (s260-pin "rst_n" pre) (car rx) (s260-pin "sending" pre)
                     (nth 0 saved) (nth 1 saved) (nth 2 saved) (nth 3 saved) (nth 4 saved)
                     (cadr rx) (nth 5 saved) (nth 6 saved)
                     (s260-pin "core_busy" pre) (s260-pin "sample_busy" pre)
                     (s260-pin "done" pre) (s260-pin "winner" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth
                                        car-cons cdr-cons (:e svar) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-clear-projection-is-the-second-packet-output-contact
  (equal (nth 1 (s03-measured-paths *s03-packet-output-paths* pre)) (s260-pin "clear" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e svar) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pin ,common))
       (pre `(mv-nth 1 (s03-configured-source-edge prior pin ,common)))
       (work `(mv-nth 1 (s03-work-edge ,env)))
       (saved '(s03-saved-parser-and-counters prior))
       (rx `(s03-measured-paths '("rx_valid" "rx_byte") ,pre))
       (partial '(acl2::tp-get :partial reference))
       (wait '(acl2::tp-get :wait reference))
       (expected '(if (acl2::s03-sampled-reference-receives-clear-p reference) 1 0))
       (base '((equal (car pin) 1)
               (s03-service-command-state-matches-reference-p prior reference)
               (s03-saved-parser-fields-defined-p prior)
               (s03-saved-transmit-state-matches-reference-p prior cursor nil))))
    `(progn
       (local (defthmd s03-the-related-parser-and-receiver-drive-the-physical-clear-decision
         (implies (and ,@base)
           (equal (s260-pin "clear" ,pre) ,expected))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state (env ,env))
                        (:instance stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                                   (pins pin) (common ,common))
                        (:instance stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
                                   (pins pin) (common ,common))
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                        (:instance s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                                   (pins pin) (common ,common) (tx nil))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("rst_n")) (env ,env))
                        (:instance s03-the-clear-parser-vector-uses-the-measured-receiver-and-saved-header-contact-order (pre ,pre))
                        (:instance s03-the-clear-projection-is-the-second-packet-output-contact (pre ,pre))
                        (:instance s03-a-typed-released-packet-cut-has-the-reference-clear-bit-for-arbitrary-tail-words
                                   (valid (car ,rx)) (rx (cadr ,rx))
                                   (index (nth 0 ,saved)) (opcode (nth 1 ,saved))
                                   (lo (nth 2 ,saved)) (hi (nth 3 ,saved)) (crc (nth 4 ,saved))
                                   (actual-wait (nth 5 ,saved)) (length (nth 6 ,saved))
                                   (core-busy (s260-pin "core_busy" ,pre))
                                   (sample-busy (s260-pin "sample_busy" ,pre))
                                   (done (s260-pin "done" ,pre)) (winner (s260-pin "winner" ,pre))
                                   (partial ,partial) (wait ,wait)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-service-command-state-matches-reference-p
                                               s03-saved-parser-matches-reference-p s03-saved-parser-fields-defined-p
                                               acl2::s03-sampled-reference-receives-clear-p s03-measured-paths s260-pin
                                               (:e s03-known-measured-paths-p) (:e endp) (:e svar)
                                               car-cons cdr-cons cons-equal (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-related-uart-history-determines-physical-clear-without-a-completion-or-winner-premise
         (implies (and ,@base)
           (and (equal (s260-pin "clear" ,work) ,expected)
                (implies (not (acl2::s03-sampled-reference-receives-clear-p reference))
                  (s03-release-sampling-without-clear-p ,pre))))
         :hints (("Goal"
                  :use (s03-the-related-parser-and-receiver-drive-the-physical-clear-decision
                        (:instance s03-the-work-clock-measures-the-binary-reset-input (pins pin) (common ,common))
                        (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                                   (paths '("rst_n" "clear")) (env ,env)))
                  :in-theory (union-theories '(s03-configured-source-edge s03-release-sampling-without-clear-p
                                               s03-measured-paths s260-pin car-cons cdr-cons cons-equal
                                               (:e s03-known-measured-paths-p) (:e endp) (:e svar) (:e bitp) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
