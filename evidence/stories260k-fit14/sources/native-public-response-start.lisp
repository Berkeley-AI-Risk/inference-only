(in-package "SV")
(include-book "board-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defund s14-decoded-parser-inputs (env) (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env)) (checksum (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env))) (s14-parser-env idx op low high checksum valid byte rst sending busy done length)))
(defund s14-decodable-service-request-p (env) (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env)) (checksum (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env))) (and (s14-parser-valid idx op low high checksum) (unsigned-byte-p 8 byte)
     (bitp valid) (bitp rst) (bitp sending) (bitp busy) (bitp done) (unsigned-byte-p 8 length))))
(defund s14-decoded-request-response-start (env) (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env))) (b* ((input (and (eql rst 1) (eql sending 0) (eql valid 1) byte))
      ((mv frame &) (acl2::tp-packet input (s14-prefix idx op low high)))
      (ok (and frame (equal (nth 4 frame) (acl2::tp-crc (take 4 frame) 0)) (< high 16) (< op 3)))
      (tok (+ low (ash high 8)))
      (start-p (and (eql busy 0) ok (eql op 1) (eql tok 0) (< 0 length) (<= length 128)))
      (clear-p (s14-clear-frame-p frame)))
   (if (or clear-p (eql done 1) (and frame (eql busy 0) (not start-p))) 1 0))))
(local (defthm s14-request-lookup-of-a-single-binding
 (equal (svex-env-lookup key (cons (cons name val) env))
     (if (and (svar-p name) (equal (svar-fix key) name)) (4vec-fix val) (svex-env-lookup key env)))
 :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))
(local (defthmd s14-dispatch-env-contains-all-required-values
 (svex-envs-agree (svex-vars (nth 4 *s14-dispatch-eqs*)) env (s14-decoded-parser-inputs env))
 :hints (("Goal" :in-theory (enable s14-decoded-parser-inputs s14-parser-env svex-envs-agree
                s14-request-lookup-of-a-single-binding) :do-not-induct t))))
(local (defthmd s14-request-bits-are-unsigned
 (implies (bitp bit) (unsigned-byte-p 1 bit)) :hints (("Goal" :in-theory (enable bitp)))))
(local (defthmd s14-fifth-dispatch-value-is-the-last
 (equal (svex-eval (nth 4 *s14-dispatch-eqs*) env) (nth 4 (svexlist-eval *s14-dispatch-eqs* env)))
 :hints (("Goal" :in-theory (union-theories '(svexlist-eval nth (:e zp) (:e binary-+) (:e endp) (:e nth) (:e car)
            (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd s14-original-reply-strobe-follows-the-decoded-service-frame
 (implies (s14-decodable-service-request-p env)
   (equal (svex-eval (nth 4 *s14-dispatch-eqs*) env) (s14-decoded-request-response-start env)))
 :hints (("Goal" :use (s14-dispatch-env-contains-all-required-values
   (:instance svex-eval-when-envs-agree (x (nth 4 *s14-dispatch-eqs*)) (env1 env) (env2 (s14-decoded-parser-inputs env)))
   (:instance s14-fifth-dispatch-value-is-the-last (env (s14-decoded-parser-inputs env)))
   (:instance s14-accepted-commands-and-reply-start (idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env)) (checksum (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env))))
 :in-theory (union-theories '(s14-decodable-service-request-p s14-decoded-parser-inputs s14-request-bits-are-unsigned
     s14-decoded-request-response-start nth (:e zp) (:e binary-+) (:e nth) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
