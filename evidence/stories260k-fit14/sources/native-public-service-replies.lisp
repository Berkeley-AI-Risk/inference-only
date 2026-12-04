(in-package "SV")
(include-book "service-io" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; These two original SVEX equations depend only on the connected parser
; words, dispatch controls, and the nine-bit winner. Cached/tape_addr are
; absent in the output cones, as the complete support check shows.
(assert-event (subsetp-equal (svexlist-vars *s14-reply-meta*) (append *s14-parser-inputs* '("winner"))))
(defund s14-canonical-service-metadata-env (env)
 (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (lo (svex-env-lookup "low_byte" env)) (hi (svex-env-lookup "high_byte" env)) (crc (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env)) (winner (svex-env-lookup "winner" env))) (append (s14-parser-env idx op lo hi crc valid byte rst sending busy done length)
                 (list (cons "winner" winner) (cons "cached" 0) (cons "tape_addr" 0)))))
(defund s14-reply-classification-inputs-p (env)
 (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (lo (svex-env-lookup "low_byte" env)) (hi (svex-env-lookup "high_byte" env)) (crc (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env)) (winner (svex-env-lookup "winner" env))) (and (s14-parser-valid idx op lo hi crc) (unsigned-byte-p 8 byte)
          (bitp valid) (bitp rst) (bitp sending) (bitp busy) (bitp done)
          (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner))))
(defund s14-decoded-service-reply (env)
 (let ((idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (lo (svex-env-lookup "low_byte" env)) (hi (svex-env-lookup "high_byte" env)) (crc (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env)) (winner (svex-env-lookup "winner" env))) (b* (((mv frame &) (acl2::tp-packet (and (eql rst 1) (eql sending 0) (eql valid 1) byte)
                                  (s14-prefix idx op lo hi)))
        (well (and (equal crc byte) (< hi 16) (< op 3)))
        (tok (+ lo (* 256 (loghead 4 hi))))
        (clear (s14-clear-frame-p frame))
        (append-p (and frame well (eql op 0) (< tok 512) (eql busy 0) (< length 128))))
   (list (cond (clear 130) ((eql done 1) 129) ((not well) 207) (append-p 128) (t (logior 192 op)))
         (if (eql done 1) winner 0)))))
(local (defthm s14-reply-lookup-of-a-single-binding
 (equal (svex-env-lookup key (cons (cons name val) env))
     (if (and (svar-p name) (equal (svar-fix key) name)) (4vec-fix val) (svex-env-lookup key env)))
 :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))
(local (defthmd s14-metadata-env-contains-all-and-only-the-required-values
 (svex-envs-agree (svexlist-vars *s14-reply-meta*) env (s14-canonical-service-metadata-env env))
 :hints (("Goal" :in-theory (enable s14-canonical-service-metadata-env s14-parser-env svex-envs-agree
                s14-reply-lookup-of-a-single-binding) :do-not-induct t))))
(defthmd s14-original-transmit-metadata-refines-the-decoded-service-frame
 (implies (s14-reply-classification-inputs-p env)
   (equal (svexlist-eval *s14-reply-meta* env) (s14-decoded-service-reply env)))
 :hints (("Goal" :use (s14-metadata-env-contains-all-and-only-the-required-values
   (:instance svexlist-eval-when-envs-agree (x *s14-reply-meta*) (env1 env) (env2 (s14-canonical-service-metadata-env env)))
   (:instance s14-tape-write-data-address-and-reply (idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env)) (lo (svex-env-lookup "low_byte" env)) (hi (svex-env-lookup "high_byte" env)) (crc (svex-env-lookup "checksum" env)) (valid (svex-env-lookup "rx_valid" env)) (byte (svex-env-lookup "rx_byte" env)) (rst (svex-env-lookup "rst_n" env)) (sending (svex-env-lookup "sending" env)) (busy (svex-env-lookup "busy" env)) (done (svex-env-lookup "done" env)) (length (svex-env-lookup "length" env)) (winner (svex-env-lookup "winner" env)) (cached 0) (tape-addr 0)))
 :in-theory (union-theories '(s14-reply-classification-inputs-p s14-canonical-service-metadata-env
     s14-decoded-service-reply (:e unsigned-byte-p)) (theory 'minimal-theory))
 :do-not '(preprocess) :do-not-induct t)))
