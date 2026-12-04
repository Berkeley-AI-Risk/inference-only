(in-package "SV")
(include-book "routed-tape-cold-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defun m5d-tap-winner-ports-present (n)
 (if (zp n) t (and (svex-lookup (m5d-tap-port-bit "winner" (1- n)) (cadr (s14-machine-tables)))
                     (m5d-tap-winner-ports-present (1- n)))))
(assert-event (m5d-tap-winner-ports-present 9))
(local (defthmd m5d-tap-particular-winner-port-present
 (implies (and (natp p) (natp n) (< p n) (m5d-tap-winner-ports-present n))
   (svex-lookup (m5d-tap-port-bit "winner" p) (cadr (s14-machine-tables))))
 :hints (("Goal" :induct (m5d-tap-winner-ports-present n) :in-theory (e/d (m5d-tap-winner-ports-present)
    (m5d-tap-port-bit s14-machine-tables svex-lookup))))))
(local (defthmd m5d-tap-winner-is-original-board-pin
 (implies (and (natp p) (< p 9))
    (equal (m5d-kv-probe-bit (m5d-tap-port-bit "winner" p) prior rx)
     (svex-env-lookup (m5d-tap-port-bit "winner" p) (m5d-kv-board-low prior rx))))
 :hints (("Goal" :use ((:instance m5d-tap-particular-winner-port-present (n 9))
       (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock (name (m5d-tap-port-bit "winner" p))))
   :in-theory (union-theories '(m5d-kv-board-low (:e natp) (:e m5d-tap-winner-ports-present)) (theory 'minimal-theory))))))
(defun m5d-tap-original-winner (n prior rx)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-tap-original-winner (1- n) prior rx)
       (svex-env-lookup (m5d-tap-port-bit "winner" (1- n)) (m5d-kv-board-low prior rx)))))
(defun m5d-tap-packed-argument (n hi lo)
 (if (zp n) 0 (let ((p (1- n)))
  (4vec-concat p (m5d-tap-packed-argument p hi lo) (4vec-concat 1 (if (< p 8) (4vec-rsh p lo) hi) 0)))))
(local (fgl::def-fgl-thm m5d-tap-packed-nine-bits-are-the-received-ordinal
 (implies (and (unsigned-byte-p 8 hi) (< hi 2) (unsigned-byte-p 8 lo))
      (equal (m5d-tap-packed-argument 9 hi lo) (+ lo (* 256 hi)))) :rule-classes nil))
(defthmd m5d-tap-public-store-selects-the-nine-real-winner-pins-or-the-two-saved-request-bytes
 (implies (and (natp n) (<= n 9))
    (equal (m5d-tap-public-store-word n prior rx)
      (if (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) 1)
         (m5d-tap-original-winner n prior rx)
       (m5d-tap-packed-argument n (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "low_byte" 8 prior)))))
 :hints (("Goal" :induct (m5d-tap-down n)
   :in-theory (e/d (m5d-tap-down m5d-tap-public-store-word m5d-tap-packed-argument m5d-tap-public-write-bit
     m5d-tap-public-argument-bit m5d-tap-original-winner m5d-tap-winner-is-original-board-pin)
     (m5d-kv-probe-bit m5d-tap-port-bit m5d-kv-entry-count m5d-kv-board-low svex-env-lookup 4vec-rsh 4vec-concat)))))
(defthmd m5d-native-valid-append-writes-the-numeric-request-token-at-prior-length
 (let ((high (s14-public-native-high prior 1 rx)) (lo (m5d-kv-entry-count "low_byte" 8 prior))
            (hi (m5d-kv-entry-count "high_byte" 8 prior)))
  (implies (and (m5d-tap-command-append-p prior) (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) 0)
    (m5d-tap-service-write-typed prior rx) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 lo) (m5d-tap-index-p probe 0))
    (equal (m5d-tap-stored-word probe 9 high)
       (if (equal probe (m5d-kv-entry-length prior)) (+ lo (* 256 hi)) (m5d-tap-stored-word probe 9 prior)))))
 :hints (("Goal" :use (m5d-public-append-and-step-completion-update-exactly-one-cold-native-tape-word
    (:instance m5d-tap-public-store-selects-the-nine-real-winner-pins-or-the-two-saved-request-bytes (n 9))
    (:instance m5d-tap-packed-nine-bits-are-the-received-ordinal (hi (m5d-kv-entry-count "high_byte" 8 prior))
           (lo (m5d-kv-entry-count "low_byte" 8 prior))))
    :in-theory (union-theories '(m5d-tap-service-write-p m5d-tap-command-append-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))
(defthmd m5d-native-done-writes-the-original-nine-winner-pins-even-at-full-length
 (let ((high (s14-public-native-high prior 1 rx)))
  (implies (and (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) 1)
    (m5d-tap-service-write-typed prior rx) (m5d-tap-index-p probe 0))
    (equal (m5d-tap-stored-word probe 9 high)
       (if (equal probe (m5d-kv-entry-length prior)) (m5d-tap-original-winner 9 prior rx) (m5d-tap-stored-word probe 9 prior)))))
 :hints (("Goal" :use (m5d-public-append-and-step-completion-update-exactly-one-cold-native-tape-word
     (:instance m5d-tap-public-store-selects-the-nine-real-winner-pins-or-the-two-saved-request-bytes (n 9)))
    :in-theory (union-theories '(m5d-tap-service-write-p (:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-tape-slot-128-receives-the-terminal-winner-and-frames-all-lower-slots
 (let* ((view (list 1 0 103 7 511 j k ell pos limit)) (env (s14-public-native-base 1 rx prior))
        (high (s14-public-native-high prior 1 rx)))
  (implies (and (equal (m5d-kv-entry-length prior) 128) (equal (m5d-vg-cursor-view prior) view)
        (s14-progress-domain view) (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx)
        (m5d-tap-known-port :done 0 env) (m5d-tap-service-write-typed prior rx) (m5d-tap-index-p probe 0))
    (equal (m5d-tap-stored-word probe 9 high)
       (if (equal probe 128) (m5d-tap-original-winner 9 prior rx) (m5d-tap-stored-word probe 9 prior)))))
 :hints (("Goal" :use (m5d-native-done-writes-the-original-nine-winner-pins-even-at-full-length
     (:instance m5d-tape-native-done-signal-in-running-cursor-coordinates (pc 103) (age 7) (i 511)))
    :in-theory (union-theories '((:e m5d-tap-scheduled-done) (:e equal)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-tpw-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-tpw-two
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-all (list a b)) env)
     (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-all svex-eval svexlist-eval svex-apply bitp 4vec-bitand)))))
(local (defthmd m5d-tpw-limit
 (implies (member-equal width '(1 3 7 8 9))
   (equal (svex-eval (s14-public-limit-term width rhs) env)
          (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-tpw-svar
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-tpw-reset-pin
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable bitp s14-public-base-env svex-env-lookup) :do-not-induct t))))
(local (defthmd m5d-tpw-reset-input
 (implies (bitp rst)
   (equal (svex-eval (svex-var "service_rst_n") (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance m5d-tpw-reset-pin (params (cadddr (s14-machine-tables)))))
  :in-theory (union-theories '(s14-public-native-base m5d-tpw-svar) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd m5d-tpw-reset-active
 (equal (svex-eval (m5d-tap-reset-guard) (s14-public-native-base 1 rx prior)) 1)
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-reset-guard m5d-tap-high-reset m5d-tpw-equality
       m5d-tpw-limit m5d-tpw-reset-input (:e bitp) (:e member-equal) (:e 4vec-concat)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))))))
(local (defthmd m5d-tpw-old-busy-expression
 (equal (car (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (m5d-tap-field "busy_Z" 1))
 :hints (("Goal" :in-theory (union-theories '((:e car) (:e m5d-vg-prior-terms) (:e m5d-tap-field)) (theory 'minimal-theory))))))
(defthmd m5d-tape-native-idle-prevents-a-simultaneous-completion
 (implies (and (equal (m5d-kv-entry-count "busy_Z" 1 prior) 0)
       (m5d-tap-known-port :idle-done 0 (s14-public-native-base 1 rx prior)))
   (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) 0))
 :hints (("Goal" :use ((:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :idle-done) (p 0) (env (s14-public-native-base 1 rx prior)))
       (:instance m5d-tpw-two (a (m5d-tap-reset-guard)) (b (m5d-vg-test '=== (m5d-tap-field "busy_Z" 1) 0))
       (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-tap-known-port m5d-kv-probe-bit m5d-tap-checked-kind m5d-tap-port-check
      m5d-tpw-old-busy-expression m5d-tpw-equality m5d-tpw-reset-active m5d-tap-projected-field-is-an-actual-native-register
      (:e natp) (:e <) (:e member-equal) (:e bitp) (:e equal) car-cons cdr-cons svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
        (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-every-accepted-append-fills-the-new-slot-with-the-two-byte-public-argument
 (let ((high (s14-public-native-high prior 1 rx)) (lo (m5d-kv-entry-count "low_byte" 8 prior))
            (hi (m5d-kv-entry-count "high_byte" 8 prior)))
  (implies (and (m5d-tap-command-append-p prior) (m5d-tap-known-port :idle-done 0 (s14-public-native-base 1 rx prior))
    (m5d-tap-service-write-typed prior rx) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 lo) (m5d-tap-index-p probe 0))
    (equal (m5d-tap-stored-word probe 9 high)
       (if (equal probe (m5d-kv-entry-length prior)) (+ lo (* 256 hi)) (m5d-tap-stored-word probe 9 prior)))))
 :hints (("Goal" :use (m5d-tape-native-idle-prevents-a-simultaneous-completion
               m5d-native-valid-append-writes-the-numeric-request-token-at-prior-length)
     :in-theory (union-theories '(m5d-tap-command-append-p) (theory 'minimal-theory)) :do-not-induct t)))

