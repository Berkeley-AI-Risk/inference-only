(in-package "SV")
(include-book "native-owner-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-known" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s14-native-public-known-input-masks*
  (append *s14-fitted-completion-inputs* *s14-receiver-state-masks*))

(local
 (defthmd s14-known-truncation-supplies-the-original-register-mask
  (implies (and (natp width) (integerp (4vec-concat width value 0)))
     (4vec-boolmaskp value (logmask width)))
  :hints (("Goal" :in-theory
   (e/d (4vec-concat 4vec-boolmaskp 4vec 4vec->lower 4vec->upper
         bitops::logand-with-bitmask bitops::bitmaskp-of-logmask bitops::integer-length-of-logmask
         bitops::loghead-of-logxor bitops::logxor-of-self)
        (logmask))))))

(local
 (defthmd s14-known-truncated-physical-word-evaluates-as-its-low-slice
   (implies (member-equal width '(1 2 3 4 7 8 9 10))
     (equal (svex-eval (s14-public-limit-term width word) env)
            (4vec-concat width (svex-eval word env) 0)))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)
            :do-not-induct t))))

(defun s14-certify-next-public-mask (path width name)
  (declare (xargs :mode :program))
  (b* ((test-width (case width (4 8) (9 10) (otherwise width)))
       (word (s14-public-limit-term width (s14-public-register-form path)))
       (check (s14-public-unsigned-check test-width word))
       (difference (s14-public-bit-difference check -1))
       (proof (s14-public-proof-for-difference difference *s14-native-public-known-input-masks*)))
    `(defthmd ,name
       (implies (and (bitp rst) (bitp rx)
               (svex-env-boolmasks-ok (s14-public-native-base rst rx prior)
                                      *s14-native-public-known-input-masks*))
         (4vec-boolmaskp
          (svex-env-lookup (s14-public-register-key ',path)
                           (s14-public-native-high prior rst rx))
          ,(logmask width)))
       :hints (("Goal"
         :use ((:instance s14-public-verified-outputs-agree
                 (lhs ',check) (rhs -1) (masks *s14-native-public-known-input-masks*)
                 (proof ',proof) (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-symbolic-unsigned-check-is-the-integer-type
                (w ,test-width) (term ',word) (env (s14-public-native-base rst rx prior)))
               (:instance s14-known-truncated-physical-word-evaluates-as-its-low-slice
                (width ,width) (word (s14-public-register-form ',path))
                (env (s14-public-native-base rst rx prior)))
               (:instance s14-public-fitted-register-on-the-real-rising-edge (name ',path))
               (:instance s14-known-truncation-supplies-the-original-register-mask
                         (width ,width)
                         (value (svex-env-lookup (s14-public-register-key ',path)
                                             (s14-public-native-high prior rst rx)))))
        :in-theory (union-theories '((:e s14-public-register-form) (:e s14-public-limit-term)
              (:e s14-public-unsigned-check) (:e s14-snapshot-verified-proof)
              (:e s14-public-bit-difference) svex-eval-of-quoted (:e svar-boolmasks-p)
              (:e svex-kind) (:e svex-quote->val) (:e member-equal) (:e logmask)
              (:e 4vec-fix) (:e natp) unsigned-byte-p integer-range-p)
            (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-certify-next-public-mask "busy_Z" 1 's14-native-next-busy-bit-is-known)))
(make-event (value (s14-certify-next-public-mask "sending" 1 's14-native-next-sending-bit-is-known)))
(make-event (value (s14-certify-next-public-mask "length" 8 's14-native-next-length-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "cached" 8 's14-native-next-raw-cache-bits-are-known)))

(make-event (value (s14-certify-next-public-mask "rx_index" 3 's14-native-next-parser-index-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "opcode" 8 's14-native-next-parser-opcode-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "low_byte" 8 's14-native-next-parser-low-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "high_byte" 8 's14-native-next-parser-high-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "checksum" 8 's14-native-next-parser-crc-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "rx_valid" 1 's14-native-next-rx-valid-bit-is-known)))
(make-event (value (s14-certify-next-public-mask "rx_byte" 8 's14-native-next-rx-byte-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "tx_index" 3 's14-native-next-tx-index-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "response_low" 8 's14-native-next-response-low-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "response_high" 1 's14-native-next-response-high-bit-is-known)))
(make-event (value (s14-certify-next-public-mask "response_crc" 8 's14-native-next-response-crc-bits-are-known)))
(make-event (value (s14-certify-next-public-mask '("tx" . "counter_q") 8 's14-native-next-tx-counter-bits-are-known)))
(make-event (value (s14-certify-next-public-mask '("tx" . "bit_q") 4 's14-native-next-tx-bit-index-bits-are-known)))
(make-event (value (s14-certify-next-public-mask '("tx" . "shift_q") 9 's14-native-next-tx-shift-bits-are-known)))
(make-event (value (s14-certify-next-public-mask "busy_q" 1 's14-native-next-uart-busy-bit-is-known)))
