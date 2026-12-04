(in-package "SV")
(include-book "native-public-tx-dispatch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-uart-quiet" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tx-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defund s14-encode-fitted-uart-sample (rst respond kind tok)
 (logapp 1 rst (logapp 1 respond (logapp 8 kind (loghead 9 tok)))))
(fgl::def-fgl-thm s14-packed-uart-sample-recovers-each-observed-port
 (implies (and (bitp rst) (bitp respond) (unsigned-byte-p 8 kind) (unsigned-byte-p 9 tok))
  (b* ((word (s14-encode-fitted-uart-sample rst respond kind tok)))
   (and (integerp word) (equal (logcar word) rst) (equal (logbit 1 word) respond)
        (equal (loghead 8 (logtail 2 word)) kind) (equal (loghead 9 (logtail 10 word)) tok))))
 :rule-classes nil)
(defund s14-fitted-uart-word (base)
 (let ((ports (s14-public-low-response-values base)))
   (s14-encode-fitted-uart-sample (svex-env-lookup "service_rst_n" base) (car ports) (s14-public-accepted-reply-kind base) (caddr ports))))
(local (defthmd s14-the-real-uart-uses-the-observed-pins
 (implies (and (bitp rst) (bitp respond) (unsigned-byte-p 8 kind) (unsigned-byte-p 9 tok)
               (or (eql (caar s) 0) (eql respond 0)))
   (equal (s14-uart-edge s (s14-encode-fitted-uart-sample rst respond kind tok))
          (s14-transmit-step s rst respond kind tok)))
 :hints (("Goal" :use (s14-packed-uart-sample-recovers-each-observed-port)
            :in-theory (union-theories '(s14-uart-edge) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-reset-pin-from-any-public-base
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable s14-public-base-env svex-env-lookup bitp 4vec-fix 4vec-p)))))
(local (defthmd s14-native-tx-sees-the-qualified-reset
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance s14-reset-pin-from-any-public-base (params (cadddr (s14-machine-tables)))))
           :in-theory (union-theories '(s14-public-native-base) (theory 'minimal-theory))))))
(local (defthmd s14-real-reply-selects-only-an-authenticated-kind
 (b* ((r (s14-public-low-response-values base)) (s (s14-fitted-transmitter-view base)))
  (implies (bitp (car r))
    (equal (s14-transmit-step s rst (car r) (s14-public-accepted-reply-kind base) (caddr r))
           (s14-transmit-step s rst (car r) (cadr r) (caddr r)))))
 :hints (("Goal" :cases ((equal (car (s14-public-low-response-values base)) 1))
   :use ((:instance s14-fitted-quiet-serializer-allows-a-numeric-placeholder
           (env base) (kind (cadr (s14-public-low-response-values base))) (tok (caddr (s14-public-low-response-values base)))))
   :in-theory (union-theories '(s14-public-accepted-reply-kind bitp) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-fitted-transmitter-goes-through-original-uart-history-transition
 (b* ((base (s14-public-native-base rst rx prior)) (s (s14-fitted-transmitter-view base)) (word (s14-fitted-uart-word base)))
  (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
                (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx)))
     (and (integerp word)
          (equal (s14-fitted-transmitter-view (s14-public-native-high prior rst rx)) (s14-uart-edge s word)))))
 :hints (("Goal" :use ((:instance s14-real-reply-selects-only-an-authenticated-kind (base (s14-public-native-base rst rx prior)))
      s14-fitted-transmitter-rising-edge-is-the-complete-source-clock
      s14-fitted-active-serializer-cannot-receive-a-replacement-reply
      (:instance s14-transmit-data-widths-follow-from-prior-native-inputs (env (s14-public-native-base rst rx prior)))
      (:instance s14-the-real-uart-uses-the-observed-pins
       (s (s14-fitted-transmitter-view (s14-public-native-base rst rx prior)))
       (respond (car (s14-public-low-response-values (s14-public-native-base rst rx prior))))
       (kind (s14-public-accepted-reply-kind (s14-public-native-base rst rx prior)))
       (tok (caddr (s14-public-low-response-values (s14-public-native-base rst rx prior)))))
      (:instance s14-packed-uart-sample-recovers-each-observed-port
       (respond (car (s14-public-low-response-values (s14-public-native-base rst rx prior))))
       (kind (s14-public-accepted-reply-kind (s14-public-native-base rst rx prior)))
       (tok (caddr (s14-public-low-response-values (s14-public-native-base rst rx prior))))))
   :in-theory (union-theories '(s14-fitted-uart-word s14-public-transmit-clock s14-fitted-owner-inputs-known
            s14-native-tx-sees-the-qualified-reset) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-actual-native-serial-pin-and-phase-refine-m1-on-each-clock
 (b* ((base (s14-public-native-base rst rx prior)) (s (s14-fitted-transmitter-view base))
      (word (s14-fitted-uart-word base)) (ghost-next (s14-uart-ghost-next s ghost word))
      (reference-next (s14-uart-reference-edge (s14-ghost-view ghost) word)))
  (implies (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
                (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx)) (s14-ghost-agrees s ghost))
     (and (s14-ghost-agrees (s14-fitted-transmitter-view (s14-public-native-high prior rst rx)) ghost-next)
          (equal (s14-ghost-view ghost-next) reference-next)
          (equal (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
                 (acl2::tp-tx-pin reference-next)))))
 :hints (("Goal" :use (s14-fitted-transmitter-goes-through-original-uart-history-transition
      s14-real-postedge-uart-equals-transmitter-view-wire
      (:instance s14-any-uart-edge-with-reset (s (s14-fitted-transmitter-view (s14-public-native-base rst rx prior)))
       (g ghost) (word (s14-fitted-uart-word (s14-public-native-base rst rx prior)))))
   :in-theory (union-theories '(s14-uart-local-result s14-fitted-owner-inputs-known)
                     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
