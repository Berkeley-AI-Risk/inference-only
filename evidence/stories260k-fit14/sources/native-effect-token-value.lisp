(in-package "SV")
(include-book "native-effect-m1-demand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd s14-effect-complete-parser-frame-exposes-the-two-operand-bytes
 (mv-let (frame rest) (acl2::tp-packet byte (s14-prefix idx op low high)) (declare (ignore rest))
    (implies (consp frame)
       (and (equal (nth 2 frame) low) (equal (nth 3 frame) high))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-packet s14-prefix len binary-append nth
              (:e len) (:e binary-append) (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons)
              (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-finished-request-has-its-two-old-native-parser-bytes
 (let ((frame (s14-uart-received-command env)))
  (implies (consp frame) (and (equal (nth 2 frame) (svex-env-lookup "low_byte" env))
                              (equal (nth 3 frame) (svex-env-lookup "high_byte" env)))))
 :hints (("Goal" :use ((:instance s14-effect-complete-parser-frame-exposes-the-two-operand-bytes
           (idx (svex-env-lookup "rx_index" env)) (op (svex-env-lookup "opcode" env))
           (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env))
           (byte (and (eql (svex-env-lookup "rst_n" env) 1) (eql (svex-env-lookup "sending" env) 0)
                           (s14-uart-old-valid-byte env)))))
    :in-theory (union-theories '(s14-uart-received-command s14-uart-current-prefix) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(local (defthmd s14-effect-two-bytes-pack-their-nine-bit-token
 (implies (and (unsigned-byte-p 8 low) (unsigned-byte-p 8 high) (< (+ low (* 256 high)) 512))
    (equal (4vec-concat 8 low (4vec-concat 1 high 0)) (+ low (* 256 high))))
 :hints (("Goal" :cases ((equal high 0) (equal high 1))
   :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec 2vec-p 4vec-p
                      logapp acl2::expt2 bitops::ash-is-expt-*-x unsigned-byte-p integer-range-p)))))
(local (defthmd s14-effect-good-packet-is-a-true-frame
 (implies (s14-effect-m1-good-append-p (s14-uart-received-command env) length)
          (consp (s14-uart-received-command env)))
 :hints (("Goal" :in-theory (union-theories '(s14-effect-m1-good-append-p acl2::tp-kind s14-uart-received-command
   s14-uart-current-prefix s14-prefix acl2::tp-packet binary-append len (:e len) (:e binary-+)
   car-cons cdr-cons) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-effect-accepted-word-equals-the-original-reference-token-with-its-full-value
 (let ((frame (s14-uart-received-command env)) (low (svex-env-lookup "low_byte" env)) (high (svex-env-lookup "high_byte" env)))
  (implies (and (s14-reply-classification-inputs-p env) (s14-effect-m1-good-append-p frame length))
    (equal (4vec-concat 8 low (4vec-concat 1 high 0)) (acl2::tp-token frame))))
 :hints (("Goal" :use (s14-effect-good-packet-is-a-true-frame s14-effect-finished-request-has-its-two-old-native-parser-bytes
      (:instance s14-effect-two-bytes-pack-their-nine-bit-token (low (svex-env-lookup "low_byte" env))
         (high (svex-env-lookup "high_byte" env))))
    :in-theory (union-theories '(s14-effect-m1-good-append-p acl2::tp-token s14-reply-classification-inputs-p
       s14-parser-valid unsigned-byte-p integer-range-p nfix) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
