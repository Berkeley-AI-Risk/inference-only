(in-package "SV")
(include-book "native-uart-owner-fields" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-m1-uart-commands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

; This relation uses the fields which the original decoder reads before the
; rising edge.  Terminal winner is the M1 read after the slot destination
; write, so a stale winner cannot justify a completion.
(defund s14-uart-m1-serial-owner-cut (prior rst rx rom s)
 (b* ((base (s14-public-native-base rst rx prior))
      (env (s14-fitted-metadata-env base))
      (front (s14-front-view (s14-native-front-view prior)))
      (mode (s14-fitted-public-mode prior))
      (busy (acl2::tp-get :plan s))
      (packet (s14-m1-received-frame s))
      (done (svex-env-lookup "done" env)))
   (and (equal (nth 6 (car front)) (nth 6 (acl2::tp-get :rx s)))
        (equal (cadr front) (acl2::tp-get :partial s))
        (equal (car mode) (if busy 1 0))
        (equal (caddr mode) (len (acl2::tp-get :tape s)))
        (equal done (if (and busy (s14-m1-terminal-edge rom s)
                                (not (s14-clear-frame-p packet))) 1 0))
        (implies (eql done 1) (equal (svex-env-lookup "winner" env) (s14-m1-terminal-winner rom s))))))
(defthmd s14-uart-empty-phase-and-prior-serial-owner-determine-the-received-command
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (eql rst 1) (not (s14-ghost-view phase))
                (s14-ghost-agrees (s14-fitted-transmitter-view prior) phase)
                (s14-native-legal-control-statep prior) (s14-uart-m1-serial-owner-cut prior rst rx rom s))
     (equal (s14-uart-received-command env) (s14-m1-received-frame s))))
 :hints (("Goal" :use (s14-uart-base-and-command-cut-share-the-sampled-reset
       s14-uart-legal-native-state-types-the-request-and-the-command-cut
       s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer
       s14-fitted-front-view-is-a-view-of-the-prior-registers
       (:instance s14-uart-ghost-phase-determines-the-physical-sending-register
          (transmitter (s14-fitted-transmitter-view prior)))
       (:instance s14-uart-physical-receiver-and-parser-publish-the-reference-byte-and-prefix
          (base (s14-public-native-base rst rx prior))))
     :in-theory (union-theories '(s14-uart-received-command s14-uart-current-prefix s14-uart-old-valid-byte
          s14-m1-received-frame s14-uart-m1-serial-owner-cut (:e bitp))
             (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthm s14-uart-positive-tape-length-means-nonempty
 (equal (< 0 (len x)) (consp x)) :hints (("Goal" :induct (len x) :in-theory (enable len)))))
(defthmd s14-uart-physical-busy-completion-and-winner-select-m1s-terminal-reply
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base)))
  (implies (and (eql rst 1) (not (s14-ghost-view phase))
                (s14-ghost-agrees (s14-fitted-transmitter-view prior) phase)
                (s14-native-legal-control-statep prior) (s14-uart-m1-serial-owner-cut prior rst rx rom s))
     (and (s14-uart-qualified-completion env)
          (equal (s14-uart-descriptor-at-cut env)
                 (s14-m1-reply-for-packet rom (s14-m1-received-frame s) s)))))
 :hints (("Goal" :use (s14-uart-legal-native-state-types-the-request-and-the-command-cut
       s14-uart-previous-native-owner-is-the-command-busy-length-and-serializer
       s14-uart-empty-phase-and-prior-serial-owner-determine-the-received-command
       (:instance s14-m1-clear-dispatch (frame (s14-m1-received-frame s))))
     :in-theory (union-theories '(s14-uart-m1-serial-owner-cut s14-uart-qualified-completion
          s14-uart-descriptor-at-cut s14-m1-reply-for-packet s14-m1-dispatch-reply
          s14-uart-positive-tape-length-means-nonempty (:e bitp)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-word-logcar-is-the-only-sampled-reset
 (implies (bitp rst) (equal (logcar (s14-encode-fitted-uart-sample rst pulse kind tok)) rst))
 :hints (("Goal" :in-theory (enable s14-encode-fitted-uart-sample bitp)))))
(defthmd s14-uart-physical-word-always-uses-the-qualified-reset
 (implies (and (bitp rst) (s14-native-legal-control-statep prior))
  (equal (logcar (s14-fitted-uart-word (s14-public-native-base rst rx prior))) rst))
 :hints (("Goal" :use (s14-uart-legal-native-state-types-the-request-and-the-command-cut
        s14-uart-base-and-command-cut-share-the-sampled-reset)
   :in-theory (union-theories '(s14-external-frame-response-word s14-word-logcar-is-the-only-sampled-reset)
              (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-fitted-complete-response-descriptor-advances-the-original-transmitter
 (b* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
      (word (s14-fitted-uart-word base)))
  (implies (and (bitp rst) (s14-native-legal-control-statep prior) (s14-uart-qualified-completion env))
      (equal (s14-uart-reference-edge nil word)
             (and (eql rst 1) (s14-m1-start-reply (s14-uart-descriptor-at-cut env))))))
 :hints (("Goal" :use (s14-uart-legal-native-state-types-the-request-and-the-command-cut
       s14-uart-base-and-command-cut-share-the-sampled-reset
       (:instance s14-uart-metadata-and-parser-read-one-physical-request (base (s14-public-native-base rst rx prior)))
       (:instance s14-uart-parser-accepted-descriptor-contains-the-original-m1-opcode-and-token
           (env (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
       (:instance s14-packed-uart-sample-recovers-each-observed-port
           (respond (s14-decoded-request-response-start (s14-fitted-metadata-env (s14-public-native-base rst rx prior))))
           (kind (if (eql (s14-decoded-request-response-start (s14-fitted-metadata-env (s14-public-native-base rst rx prior))) 1)
                    (car (s14-decoded-service-reply (s14-fitted-metadata-env (s14-public-native-base rst rx prior)))) 0))
           (tok (cadr (s14-decoded-service-reply (s14-fitted-metadata-env (s14-public-native-base rst rx prior)))))))
     :in-theory (union-theories '(s14-external-frame-response-word s14-uart-decoder-agrees
        s14-uart-reference-edge s14-m1-start-reply bitp (:e bitp) car-cons cdr-cons)
               (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-original-uart-any-phase-on-low-reset
 (implies (eql (logcar word) 0) (equal (s14-uart-reference-edge tx word) nil))
 :hints (("Goal" :in-theory (enable s14-uart-reference-edge)))))
(local (defthmd s14-original-uart-busy-phase-on-release
 (implies (and tx (eql (logcar word) 1)) (equal (s14-uart-reference-edge tx word) (acl2::tp-tx-advance tx)))
 :hints (("Goal" :in-theory (enable s14-uart-reference-edge)))))
(defthmd s14-linked-uart-advance-is-the-literal-original-m1-clock
 (b* ((base (s14-public-native-base (car pins) (cadr pins) prior)) (word (s14-fitted-uart-word base)))
  (implies (and (bitp (car pins)) (s14-native-legal-control-statep prior)
            (s14-ghost-agrees (s14-fitted-transmitter-view prior) phase)
            (equal (s14-ghost-view phase) (acl2::tp-get :tx s))
            (implies (and (eql (car pins) 1) (not (acl2::tp-get :tx s)))
                     (s14-uart-m1-serial-owner-cut prior (car pins) (cadr pins) rom s)))
      (equal (s14-uart-reference-edge (s14-ghost-view phase) word)
             (acl2::tp-get :tx (mv-nth 0 (acl2::tp-cycle pins edge rom s))))))
 :hints (("Goal" :cases ((eql (car pins) 1) (acl2::tp-get :tx s))
     :use (s14-m1-original-reference-cycle-advances-or-creates-exactly-this-transmitter
         (:instance s14-uart-physical-word-always-uses-the-qualified-reset (rst (car pins)) (rx (cadr pins)))
         (:instance s14-fitted-complete-response-descriptor-advances-the-original-transmitter (rst (car pins)) (rx (cadr pins)))
         (:instance s14-uart-physical-busy-completion-and-winner-select-m1s-terminal-reply (rst (car pins)) (rx (cadr pins))))
     :in-theory (union-theories '(bitp s14-original-uart-any-phase-on-low-reset s14-original-uart-busy-phase-on-release) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
