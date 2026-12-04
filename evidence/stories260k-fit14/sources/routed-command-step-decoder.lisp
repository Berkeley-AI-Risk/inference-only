(in-package "SV")
(include-book "routed-command-masks" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(defun m5ds-start-comparison-terms ()
 (list (m5d-tap-reset-guard)
    (m5d-vg-test '=== (m5d-tap-field "busy_Z" 1) 0) (m5d-vg-test '=== (m5d-tap-field "sending" 1) 0)
    (m5d-vg-test '=== (m5d-tap-field "rx_valid" 1) 1) (m5d-vg-test '=== (m5d-tap-field "rx_index" 3) 4)
    (m5d-vg-test '=== (m5d-tap-field "rx_byte" 8) (m5d-tap-field "checksum" 8))
    (m5d-vg-test '=== (m5d-tap-field "opcode" 8) 1) (m5d-vg-test '=== (m5d-tap-field "low_byte" 8) 0)
    (m5d-vg-test '=== (m5d-tap-field "high_byte" 8) 0) (m5d-vg-test '< 0 (m5d-tap-field "length" 8))
    (m5d-vg-test '< (m5d-tap-field "length" 8) 129)))
(defun m5ds-start-term () (svex-rewrite-top (m5d-vg-all (m5ds-start-comparison-terms))))
(defun m5ds-raw-accepted-start (prior)
 (let ((length (m5d-kv-entry-length prior)))
  (and (equal (m5d-kv-entry-count "busy_Z" 1 prior) 0) (equal (m5d-kv-entry-count "sending" 1 prior) 0)
   (equal (m5d-kv-entry-count "rx_valid" 1 prior) 1) (equal (m5d-kv-entry-count "rx_index" 3 prior) 4)
   (equal (m5d-kv-entry-count "rx_byte" 8 prior) (m5d-kv-entry-count "checksum" 8 prior))
   (equal (m5d-kv-entry-count "opcode" 8 prior) 1) (equal (m5d-kv-entry-count "low_byte" 8 prior) 0)
   (equal (m5d-kv-entry-count "high_byte" 8 prior) 0) (< 0 length) (< length 129))))
(local (defthmd m5ds-lt-of-integers
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
       4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5ds-equal-native-words
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5ds-and-two-bits
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitand (list a b)) env) (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))
(local (defthmd m5ds-and-all-bits
 (implies (m5d-tap-value-bits (svexlist-eval terms env))
  (equal (svex-eval (m5d-vg-all terms) env) (if (m5d-tap-value-all (svexlist-eval terms env)) 1 0)))
 :hints (("Goal" :induct (m5d-vg-all terms) :in-theory (e/d (m5d-vg-all svexlist-eval
        m5d-tap-value-bits m5d-tap-value-all m5ds-and-two-bits svex-apply 4vec-bitand bitp) (svex-eval svex-call))))))
(local (defthmd m5ds-limit-bit
 (equal (svex-eval (s14-public-limit-term 1 a) env) (4vec-concat 1 (svex-eval a env) 0))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-start-svar
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5ds-substituted-reset-pin
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable bitp s14-public-base-env svex-env-lookup) :do-not-induct t))))
(local (defthmd m5ds-release-input
 (implies (bitp rst)
   (equal (svex-eval (svex-var "service_rst_n") (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance m5ds-substituted-reset-pin (params (cadddr (s14-machine-tables)))))
  :in-theory (union-theories '(s14-public-native-base m5ds-start-svar) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-release-guard
 (equal (svex-eval (m5d-tap-reset-guard) (s14-public-native-base 1 rx prior)) 1)
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-reset-guard m5d-tap-high-reset m5ds-equal-native-words m5ds-limit-bit
     m5ds-release-input (:e bitp) (:e 4vec-concat) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))))))
(defthmd m5ds-raw-step-decoder-is-the-native-original-command
 (implies (integerp (m5d-kv-entry-length prior))
  (equal (svex-eval (m5ds-start-term) (s14-public-native-base 1 rx prior)) (if (m5ds-raw-accepted-start prior) 1 0)))
 :hints (("Goal" :use ((:instance m5ds-and-all-bits (terms (m5ds-start-comparison-terms)) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(m5ds-start-term svex-rewrite-top-correct m5ds-start-comparison-terms m5ds-release-guard m5ds-raw-accepted-start
       m5d-kv-entry-length m5ds-equal-native-words m5ds-lt-of-integers m5d-tap-projected-field-is-an-actual-native-register
       svexlist-eval m5d-tap-value-bits m5d-tap-value-all bitp (:e m5d-tap-value-bits) (:e m5d-tap-value-all) (:e svexlist-eval)
       car-cons cdr-cons (:e member-equal) (:e integerp) (:e bitp) (:e svex-kind) (:e svex-quote->val) svex-eval-of-quoted)
         (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5ds-raw-start-token-zero
 (let ((f (m5ds-frame-from-received-words idx op low high valid byte)))
  (implies (and (s14-parser-valid idx op low high checksum) (unsigned-byte-p 8 byte))
   (equal (and (equal (acl2::tp-kind f) 1) (equal (acl2::tp-token f) 0))
          (and (equal valid 1) (equal idx 4) (equal byte checksum) (equal op 1) (equal low 0) (equal high 0)))))
 :hints (("Goal" :cases ((equal idx 4) (equal valid 1))
    :in-theory (e/d (m5ds-frame-from-received-words s14-parser-valid s14-prefix acl2::tp-packet acl2::tp-kind acl2::tp-token unsigned-byte-p)
             (acl2::tp-crc)) :do-not-induct t))))
(local (defthmd m5ds-count-positive-is-nonempty
 (equal (< 0 (len tape)) (consp tape)) :hints (("Goal" :induct (len tape)))))
(local (defthmd m5ds-every-natural-through-128-is-below-129
 (implies (natp n) (equal (<= n 128) (< n 129)))))
(local (defthmd m5ds-launch-parser-is-legal
 (implies (s14-native-legal-control-statep prior)
  (and (s14-parser-valid (m5d-kv-entry-count "rx_index" 3 prior) (m5d-kv-entry-count "opcode" 8 prior)
           (m5d-kv-entry-count "low_byte" 8 prior) (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "checksum" 8 prior))
       (unsigned-byte-p 8 (m5d-kv-entry-count "rx_byte" 8 prior))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-legal-control-statep s14-frontp s14-native-front-view s14-rxp s14-rx-widths s14-parserp
         m5ds-original-parser-bits-are-the-five-decoder-words m5ds-native-receiver-publishes-the-old-valid-bit-and-byte
         car-cons cdr-cons nth (:e zp) (:e binary-+)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-launch-old-owner-gives-the-actual-frame
 (implies (m5ds-five-previous-owner-fields prior ref)
  (equal (m5ds-frame-from-received-words (m5d-kv-entry-count "rx_index" 3 prior) (m5d-kv-entry-count "opcode" 8 prior)
      (m5d-kv-entry-count "low_byte" 8 prior) (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "rx_valid" 1 prior)
      (m5d-kv-entry-count "rx_byte" 8 prior)) (acl2::m5ds-frame ref)))
 :hints (("Goal" :in-theory (union-theories '(m5ds-frame-from-received-words acl2::m5ds-frame m5ds-five-previous-owner-fields)
           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-exact-original-launch-class
 (implies (equal (car pins) 1)
  (equal (equal (acl2::m5ds-phase pins ref) :launch)
   (and (not (acl2::tp-get :tx ref)) (not (acl2::tp-get :plan ref))
     (equal (acl2::tp-kind (acl2::m5ds-frame ref)) 1) (equal (acl2::tp-token (acl2::m5ds-frame ref)) 0)
     (< 0 (len (acl2::tp-get :tape ref))) (< (len (acl2::tp-get :tape ref)) 129))))
 :hints (("Goal" :use ((:instance m5ds-every-natural-through-128-is-below-129 (n (len (acl2::tp-get :tape ref)))))
   :in-theory (e/d (acl2::m5ds-phase m5ds-count-positive-is-nonempty) (acl2::tp-get acl2::tp-kind acl2::tp-token acl2::m5ds-frame)) :do-not-induct t))))
(defthmd m5ds-accepted-native-step-decoder-is-the-original-m1-launch-phase
 (implies (and (equal (car pins) 1) (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref))
  (equal (m5ds-raw-accepted-start prior) (equal (acl2::m5ds-phase pins ref) :launch)))
 :hints (("Goal" :use (m5ds-exact-original-launch-class m5ds-launch-parser-is-legal m5ds-launch-old-owner-gives-the-actual-frame (:instance m5ds-raw-start-token-zero (idx (m5d-kv-entry-count "rx_index" 3 prior))
        (op (m5d-kv-entry-count "opcode" 8 prior)) (low (m5d-kv-entry-count "low_byte" 8 prior))
        (high (m5d-kv-entry-count "high_byte" 8 prior)) (checksum (m5d-kv-entry-count "checksum" 8 prior))
        (valid (m5d-kv-entry-count "rx_valid" 1 prior)) (byte (m5d-kv-entry-count "rx_byte" 8 prior)))
       )
    :in-theory (union-theories '(m5ds-five-previous-owner-fields m5ds-raw-accepted-start (:e equal)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
