(in-package "SV")
(include-book "native-effect-m1-demand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defund s14-effect-complete-received-p (env)
 (and (eql (svex-env-lookup "rst_n" env) 1) (eql (svex-env-lookup "sending" env) 0)
      (eql (svex-env-lookup "rx_valid" env) 1) (eql (svex-env-lookup "rx_index" env) 4)))
(local (defthmd s14-effect-last-held-parser-byte-produces-a-complete-frame
 (let ((f (mv-nth 0 (acl2::tp-packet byte (s14-prefix idx op low high)))))
   (and (equal (consp f) (and (not (equal byte nil)) (equal idx 4)))
        (implies (consp f) (equal (nth 1 f) op))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-packet s14-prefix mv-nth len binary-append nth endp
              (:e len) (:e binary-append) (:e nth) (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-finished-request-has-the-parsers-opcode-and-a-real-command
 (let ((f (s14-uart-received-command env)))
  (implies (s14-reply-classification-inputs-p env)
     (and (equal (consp f) (s14-effect-complete-received-p env))
          (implies (consp f) (and (equal (nth 1 f) (svex-env-lookup "opcode" env)) (acl2::tp-kind f))))))
 :hints (("Goal" :use ((:instance s14-effect-last-held-parser-byte-produces-a-complete-frame
         (idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env))
         (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env))
         (byte (and (eql (svex-env-lookup "rst_n" env) 1) (eql (svex-env-lookup "sending" env) 0)
                    (s14-uart-old-valid-byte env)))))
   :in-theory (union-theories '(s14-uart-received-command s14-uart-current-prefix s14-uart-old-valid-byte
      s14-effect-complete-received-p s14-reply-classification-inputs-p s14-parser-valid acl2::tp-kind
      unsigned-byte-p integer-range-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defund s14-effect-step-length-p (frame len)
 (and (equal (acl2::tp-kind frame) 1) (equal (acl2::tp-token frame) 0) (< 0 len) (<= len 128)))
(local (defthmd s14-effect-idle-dispatch-without-reply-iff-accepted-step
 (implies (and (consp frame) (acl2::tp-kind frame))
    (equal (not (consp (s14-m1-dispatch-reply (acl2::tp-kind frame) (acl2::tp-token frame) nil done winner length (< 0 length))))
           (s14-effect-step-length-p frame length)))
 :hints (("Goal" :in-theory (enable s14-m1-dispatch-reply s14-effect-step-length-p)))))
(local (defthmd s14-effect-pulse-selects-the-original-descriptor-cons
 (let* ((base (s14-public-native-base rst rx prior)) (env (s14-fitted-metadata-env base))
        (ports (s14-public-low-response-values base)) (d (s14-uart-descriptor-at-cut env)))
  (implies (and (bitp rst) (bitp rx) (s14-native-legal-control-statep prior))
     (equal (equal (car ports) 1) (consp d))))
 :hints (("Goal" :use ((:instance s14-effect-selected-physical-reply-code-is-the-m1-dispatch-descriptor
    (code (cadr (s14-public-low-response-values (s14-public-native-base rst rx prior)))))
    (:instance s14-effect-selected-physical-reply-code-is-the-m1-dispatch-descriptor
    (code (car (s14-uart-descriptor-at-cut (s14-fitted-metadata-env (s14-public-native-base rst rx prior)))))))
   :in-theory (union-theories '(s14-effect-reply-code-p) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-effect-atom-cannot-launch-a-step
 (implies (not (consp frame)) (not (s14-effect-step-length-p frame length)))
 :hints (("Goal" :in-theory (enable s14-effect-step-length-p acl2::tp-kind nth)))))
(defthmd s14-effect-complete-idle-command-with-no-response-is-original-step
 (let* ((base (s14-public-native-base 1 rx prior)) (env (s14-fitted-metadata-env base))
        (frame (s14-uart-received-command env)) (ports (s14-public-low-response-values base))
        (busy (svex-env-lookup "busy" env)) (length (svex-env-lookup "length" env)))
  (implies (and (bitp rx) (s14-native-legal-control-statep prior))
      (equal (and (equal busy 0) (s14-effect-complete-received-p env) (not (equal (car ports) 1)))
             (and (equal busy 0) (s14-effect-step-length-p frame length)))))
 :hints (("Goal" :cases ((equal (svex-env-lookup "busy" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))) 0)
       (consp (s14-uart-received-command (s14-fitted-metadata-env (s14-public-native-base 1 rx prior)))))
    :use ((:instance s14-effect-pulse-selects-the-original-descriptor-cons (rst 1))
       (:instance s14-uart-legal-native-state-types-the-request-and-the-command-cut (rst 1))
       (:instance s14-effect-finished-request-has-the-parsers-opcode-and-a-real-command
                  (env (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
       (:instance s14-effect-idle-dispatch-without-reply-iff-accepted-step
           (frame (s14-uart-received-command (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
           (done (eql (svex-env-lookup "done" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))) 1))
           (winner (svex-env-lookup "winner" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
           (length (svex-env-lookup "length" (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))))
   :in-theory (union-theories '(s14-uart-descriptor-at-cut s14-effect-atom-cannot-launch-a-step (:e bitp)
    (:e car) (:e cdr)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
