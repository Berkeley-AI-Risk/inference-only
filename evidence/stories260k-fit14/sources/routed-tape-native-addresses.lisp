(in-package "SV")
(include-book "routed-tape-cold-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (defthmd m5d-tap-limited-projection
 (implies (member-equal width '(1 3 7 8 9))
   (equal (svex-eval (s14-public-limit-term width rhs) env)
          (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-tap-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-tap-prior-terms-agree
  (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd m5d-tap-value-at-index
 (implies (and (natp i) (< i (len terms))) (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-tap-coord-read
 (implies (and (natp i) (< i 10))
  (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance m5d-tap-value-at-index (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (:instance m5d-tap-prior-terms-agree (rows *m5d-vg-cursor-fields*)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms)) (theory 'minimal-theory))))))
(local (defthmd m5d-tap-concrete-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-tap-concrete-less
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                         4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5d-tap-logic-and
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))
(local (defthmd m5d-tap-nth-cons-numeral
 (equal (nth n (cons a b)) (if (zp n) a (nth (1- n) b))) :hints (("Goal" :expand ((nth n (cons a b)))))))
(local (defthmd m5d-tap-reset-pin-in-generic-env
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable bitp s14-public-base-env svex-env-lookup) :do-not-induct t))))
(local (defthmd m5d-tap-reset-input
 (implies (bitp rst)
   (equal (svex-eval (svex-var "service_rst_n") (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance m5d-tap-reset-pin-in-generic-env (params (cadddr (s14-machine-tables)))))
  :in-theory (union-theories '(s14-public-native-base m5d-tap-svar-projection) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd m5d-tap-projected-field-is-an-actual-native-register
 (implies (member-equal width '(1 3 7 8 9))
  (equal (svex-eval (m5d-tap-field name width) (s14-public-native-base 1 rx prior))
         (m5d-kv-entry-count name width prior)))
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-field s14-public-previous-term m5d-kv-entry-count
       m5d-tap-limited-projection m5d-tap-svar-projection m5d-kv-raw-previous-state-is-the-actual-delayed-register
       car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-tap-prior-length-term
 (equal (svex-eval (m5d-kv-entry-length-term) (s14-public-native-base 1 rx prior)) (m5d-kv-entry-length prior))
 :hints (("Goal" :use ((:instance m5d-tap-projected-field-is-an-actual-native-register (name "length") (width 8)))
    :in-theory (union-theories '(m5d-tap-field m5d-kv-entry-length-term m5d-kv-entry-length s14-public-previous-term (:e car) (:e cdr) (:e member-equal)) (theory 'minimal-theory))))))
(local (defthmd m5d-tap-reset-guard-is-active
 (equal (svex-eval (m5d-tap-reset-guard) (s14-public-native-base 1 rx prior)) 1)
 :hints (("Goal" :in-theory (union-theories '(m5d-tap-reset-guard m5d-tap-high-reset m5d-tap-concrete-equality
       m5d-tap-limited-projection m5d-tap-reset-input (:e bitp) (:e member-equal) (:e 4vec-concat)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))))))
(local (defthmd m5d-tap-effective-pointer-value
 (implies (and (natp p) (integerp (svex-eval term env)))
  (equal (svex-eval (m5d-tap-effective-pointer term p) env) (m5d-tap-pointer (svex-eval term env) p)))
 :hints (("Goal" :in-theory (enable m5d-tap-effective-pointer m5d-tap-pointer svex-eval svexlist-eval svex-apply
               svex-kind svex-quote->val 4vec-p 4vec-fix 4vec-times 4vec-plus 2vec-p 2vec->val 4vec->upper 4vec->lower)))))
(defun m5d-tap-known-port (kind p env) (svex-env-boolmasks-ok env (m5d-tap-port-mask kind p)))
(defun m5d-tap-known-lanes (kind n env)
 (if (zp n) t (and (m5d-tap-known-port kind (1- n) env) (m5d-tap-known-lanes kind (1- n) env))))
(defthmd m5d-all-known-tape-lanes-cover-the-requested-lane
 (implies (and (natp p) (natp n) (< p n) (m5d-tap-known-lanes kind n env)) (m5d-tap-known-port kind p env))
 :hints (("Goal" :induct (m5d-tap-known-lanes kind n env) :in-theory (e/d (m5d-tap-known-lanes) (m5d-tap-known-port)))))
(defthmd m5d-tape-every-native-write-pointer-addresses-the-prior-length
 (let ((env (s14-public-native-base 1 rx prior)) (slot (m5d-kv-entry-length prior)))
  (implies (and (natp p) (< p 9) (integerp slot) (m5d-tap-known-port :wa p env))
   (equal (svex-eval (m5d-tap-wa p) env) (m5d-tap-pointer slot p))))
 :hints (("Goal" :use ((:instance m5d-certified-token-tape-address-enable-owner-and-data-pins
                           (kind :wa) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-tap-port-check m5d-tap-checked-kind m5d-tap-known-port m5d-tap-effective-pointer-value
      m5d-tap-prior-length-term car-cons cdr-cons (:e equal) (:e member-equal) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
      (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-tape-every-native-read-pointer-addresses-the-current-position
 (let ((env (s14-public-native-base 1 rx prior)) (pos (nth 8 (m5d-vg-cursor-view prior))))
  (implies (and (natp p) (< p 9) (integerp pos) (m5d-tap-known-port :ra p env))
   (equal (svex-eval (m5d-tap-ra p) env) (m5d-tap-pointer pos p))))
 :hints (("Goal" :use ((:instance m5d-certified-token-tape-address-enable-owner-and-data-pins
                           (kind :ra) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-tap-port-check m5d-tap-checked-kind m5d-tap-known-port m5d-tap-effective-pointer-value
      m5d-tap-coord-read m5d-vg-view-reads-the-actual-prior-registers car-cons cdr-cons (:e natp) (:e <) (:e equal) (:e member-equal) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
      (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-tap-write-array-pointer-for-typed-edge
 (let ((env (s14-public-native-base 1 rx prior)) (slot (m5d-kv-entry-length prior)))
  (implies (and (natp p) (< p 9) (integerp slot) (m5d-tap-known-lanes :wa 9 env))
     (equal (svex-eval (m5d-tap-wa p) env) (m5d-tap-pointer slot p))))
 :hints (("Goal" :use (m5d-tape-every-native-write-pointer-addresses-the-prior-length
    (:instance m5d-all-known-tape-lanes-cover-the-requested-lane (kind :wa) (n 9) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '((:e natp)) (theory 'minimal-theory))))))
(defun m5d-tap-down (n) (if (zp n) nil (cons n (m5d-tap-down (1- n)))))
(defthmd m5d-tap-all-actual-write-pointers
 (let ((env (s14-public-native-base 1 rx prior)) (slot (m5d-kv-entry-length prior)))
  (implies (and (integerp slot) (natp n) (<= n 9) (m5d-tap-known-lanes :wa 9 env))
    (m5d-tap-lanes-at n env slot)))
 :hints (("Goal" :induct (m5d-tap-down n)
   :in-theory (e/d (m5d-tap-down m5d-tap-lanes-at m5d-tap-write-array-pointer-for-typed-edge)
       (m5d-tap-known-port m5d-tap-known-lanes m5d-kv-entry-length m5d-tap-wa m5d-tap-pointer s14-public-native-base svex-eval)))))
(local (defthmd m5d-tap-all-two
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (m5d-vg-all (list a b)) env)
     (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-all svex-eval svexlist-eval svex-apply bitp 4vec-bitand)))))
(local (defthmd m5d-tap-all-three
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)) (bitp (svex-eval c env)))
  (equal (svex-eval (m5d-vg-all (list a b c)) env)
     (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1) (equal (svex-eval c env) 1)) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-all m5d-tap-logic-and bitp car-cons cdr-cons
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))))))
(defun m5d-tap-scheduled-done (pc age i) (and (equal pc 103) (equal age 7) (equal i 511)))
(defun m5d-tap-scheduled-read (pc age) (and (equal pc 0) (equal age 0)))
(local (defthmd m5d-tap-eval-natural
 (implies (natp n) (equal (svex-eval n env) n))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-p 4vec-fix)))))
(local (defthmd m5d-tap-tested-index-in-real-cursor
 (implies (and (natp index) (< index 10) (natp val)
       (equal (m5d-vg-cursor-view prior) values))
  (equal (svex-eval (m5d-vg-test '=== (nth index (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) val)
                    (s14-public-native-base 1 rx prior))
        (if (equal (nth index values) val) 1 0)))
 :hints (("Goal" :use ((:instance m5d-tap-coord-read (i index) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(m5d-tap-concrete-equality m5d-vg-view-reads-the-actual-prior-registers
          m5d-tap-eval-natural)
         (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5d-tape-native-read-signal-in-running-cursor-coordinates
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (env (s14-public-native-base 1 rx prior)))
  (implies (and (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
       (m5d-vg-healthy-contacts prior rx) (m5d-tap-known-port :read 0 env))
   (equal (m5d-kv-probe-bit "chip/service/tape_read_Z" prior rx) (if (m5d-tap-scheduled-read pc age) 1 0))))
 :hints (("Goal" :use (m5d-vg-reached-inputs-enable-the-certified-native-edge
       (:instance m5d-tap-tested-index-in-real-cursor (index 2) (val 0) (values (list 1 0 pc age i j k ell pos limit)))
       (:instance m5d-tap-tested-index-in-real-cursor (index 3) (val 0) (values (list 1 0 pc age i j k ell pos limit)))
       (:instance m5d-tap-all-two (a (m5d-vg-test '=== (nth 2 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 0)) (b (m5d-vg-test '=== (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 0)) (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :read) (p 0) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-tap-known-port m5d-kv-probe-bit m5d-tap-port-check m5d-tap-checked-kind
      m5d-tap-scheduled-read m5d-tap-all-two m5d-tap-concrete-equality m5d-tap-coord-read
      m5d-vg-view-reads-the-actual-prior-registers m5d-tap-nth-cons-numeral
       car-cons cdr-cons (:e equal) (:e member-equal) (:e natp) (:e <) (:e bitp) (:e binary-+) (:e zp)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd m5d-tape-native-done-signal-in-running-cursor-coordinates
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (env (s14-public-native-base 1 rx prior)))
  (implies (and (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
       (m5d-vg-healthy-contacts prior rx) (m5d-tap-known-port :done 0 env))
   (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) (if (m5d-tap-scheduled-done pc age i) 1 0))))
 :hints (("Goal" :use (m5d-vg-reached-inputs-enable-the-certified-native-edge
       (:instance m5d-tap-tested-index-in-real-cursor (index 2) (val 103) (values (list 1 0 pc age i j k ell pos limit)))
       (:instance m5d-tap-tested-index-in-real-cursor (index 3) (val 7) (values (list 1 0 pc age i j k ell pos limit)))
       (:instance m5d-tap-tested-index-in-real-cursor (index 4) (val 511) (values (list 1 0 pc age i j k ell pos limit)))
       (:instance m5d-tap-all-three (a (m5d-vg-test '=== (nth 2 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 103)) (b (m5d-vg-test '=== (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 7)) (c (m5d-vg-test '=== (nth 4 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 511)) (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :done) (p 0) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-tap-known-port m5d-kv-probe-bit m5d-tap-port-check m5d-tap-checked-kind
      m5d-tap-scheduled-done m5d-tap-all-three m5d-tap-concrete-equality m5d-tap-coord-read
      m5d-vg-view-reads-the-actual-prior-registers m5d-tap-nth-cons-numeral
       car-cons cdr-cons (:e equal) (:e member-equal) (:e natp) (:e <) (:e bitp) (:e binary-+) (:e zp)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd m5d-tape-native-write-enable-is-the-real-service-strobe
 (let ((env (s14-public-native-base 1 rx prior)))
  (implies (m5d-tap-known-port :native-enable 0 env)
    (equal (svex-eval (m5d-tap-we) env) (m5d-kv-probe-bit "chip/service/n135_3" prior rx))))
 :hints (("Goal" :use ((:instance m5d-certified-token-tape-address-enable-owner-and-data-pins
      (kind :native-enable) (p 0) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-tap-known-port m5d-tap-port-check m5d-tap-checked-kind m5d-kv-probe-bit
     (:e member-equal) (:e natp) (:e <) (:e equal) car-cons cdr-cons svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)))))
(defun m5d-tap-command-append-p (prior)
 (and (equal (m5d-kv-entry-count "busy_Z" 1 prior) 0) (equal (m5d-kv-entry-count "sending" 1 prior) 0)
      (equal (m5d-kv-entry-count "rx_valid" 1 prior) 1) (equal (m5d-kv-entry-count "rx_index" 3 prior) 4)
      (equal (m5d-kv-entry-count "rx_byte" 8 prior) (m5d-kv-entry-count "checksum" 8 prior))
      (equal (m5d-kv-entry-count "opcode" 8 prior) 0) (< (m5d-kv-entry-count "high_byte" 8 prior) 2)
      (< (m5d-kv-entry-count "length" 8 prior) 128)))
(defun m5d-tap-value-bits (xs) (if (atom xs) t (and (bitp (car xs)) (m5d-tap-value-bits (cdr xs)))))
(defun m5d-tap-value-all (xs) (if (atom xs) t (and (equal (car xs) 1) (m5d-tap-value-all (cdr xs)))))
(local (defthmd m5d-tap-conjunction-of-known-bits
 (implies (m5d-tap-value-bits (svexlist-eval terms env))
  (equal (svex-eval (m5d-vg-all terms) env) (if (m5d-tap-value-all (svexlist-eval terms env)) 1 0)))
 :hints (("Goal" :induct (m5d-vg-all terms) :in-theory (e/d (m5d-vg-all svexlist-eval
        m5d-tap-value-bits m5d-tap-value-all m5d-tap-logic-and svex-apply 4vec-bitand bitp) (svex-eval svex-call))))))
(local (defthmd m5d-tap-native-command-parser
 (implies (and (integerp (m5d-kv-entry-count "high_byte" 8 prior)) (integerp (m5d-kv-entry-count "length" 8 prior)))
  (equal (svex-eval (m5d-tap-append) (s14-public-native-base 1 rx prior)) (if (m5d-tap-command-append-p prior) 1 0)))
 :hints (("Goal" :use ((:instance m5d-tap-conjunction-of-known-bits (terms (list (m5d-vg-test '=== (m5d-tap-field "busy_Z" 1) 0) (m5d-vg-test '=== (m5d-tap-field "sending" 1) 0)
      (m5d-vg-test '=== (m5d-tap-field "rx_valid" 1) 1) (m5d-vg-test '=== (m5d-tap-field "rx_index" 3) 4)
      (m5d-vg-test '=== (m5d-tap-field "rx_byte" 8) (m5d-tap-field "checksum" 8)) (m5d-vg-test '=== (m5d-tap-field "opcode" 8) 0)
      (m5d-vg-test '< (m5d-tap-field "high_byte" 8) 2) (m5d-vg-test '< (m5d-tap-field "length" 8) 128))) (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(m5d-tap-append m5d-tap-conjunction-of-known-bits svexlist-eval m5d-tap-value-bits m5d-tap-value-all (:e svexlist-eval) (:e m5d-tap-value-bits) (:e m5d-tap-value-all) bitp m5d-tap-command-append-p
      m5d-tap-concrete-equality m5d-tap-concrete-less m5d-tap-projected-field-is-an-actual-native-register
       car-cons cdr-cons (:e m5d-vg-all) (:e bitp) (:e member-equal) (:e integerp)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-tap-or-two-bits
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitor (list a b)) env)
         (if (or (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitor bitp)))))
(defthmd m5d-tape-native-strobe-is-exactly-good-append-or-completion
 (let ((env (s14-public-native-base 1 rx prior)) (done (m5d-kv-probe-bit "chip/service/done_Z" prior rx)))
  (implies (and (integerp (m5d-kv-entry-count "high_byte" 8 prior)) (integerp (m5d-kv-entry-count "length" 8 prior))
        (bitp done) (m5d-tap-known-port :owner 0 env) (m5d-tap-known-port :native-enable 0 env))
    (equal (svex-eval (m5d-tap-we) env) (if (or (equal done 1) (m5d-tap-command-append-p prior)) 1 0))))
 :hints (("Goal" :use (m5d-tape-native-write-enable-is-the-real-service-strobe m5d-tap-native-command-parser
   (:instance m5d-tap-or-two-bits (a (m5d-kv-pre-pin "chip/service/done_Z")) (b (m5d-tap-append)) (env (s14-public-native-base 1 rx prior)))
   (:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :owner) (p 0) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-tap-known-port m5d-kv-probe-bit m5d-tap-checked-kind m5d-tap-port-check
      m5d-tap-native-command-parser m5d-tap-reset-guard-is-active m5d-tap-or-two-bits
      (:e natp) (:e <) (:e member-equal) (:e bitp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(local (defthmd m5d-tap-eval-shift-by-natural
 (implies (natp p)
  (equal (svex-eval (svex-call 'rsh (list p a)) env) (4vec-rsh p (svex-eval a env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))
(defun m5d-tap-public-argument-bit (p prior)
 (4vec-concat 1 (if (< (nfix p) 8) (4vec-rsh (nfix p) (m5d-kv-entry-count "low_byte" 8 prior))
                       (m5d-kv-entry-count "high_byte" 8 prior)) 0))
(local (defthmd m5d-tap-source-argument-is-the-old-public-parser
 (implies (natp p)
  (equal (svex-eval (m5d-tap-argument-bit p) (s14-public-native-base 1 rx prior))
         (m5d-tap-public-argument-bit p prior)))
 :hints (("Goal" :cases ((< p 8)) :in-theory (union-theories '(m5d-tap-argument-bit m5d-tap-public-argument-bit
     m5d-tap-limited-projection m5d-tap-eval-shift-by-natural m5d-tap-projected-field-is-an-actual-native-register
      (:e member-equal) nfix natp) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-tap-choose-one-public-bit
 (implies (bitp (svex-eval c env))
  (equal (svex-eval (svex-call '? (list c a b)) env)
       (if (equal (svex-eval c env) 1) (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))
(defun m5d-tap-public-write-bit (p prior rx)
 (if (equal (m5d-kv-probe-bit "chip/service/done_Z" prior rx) 1)
     (m5d-kv-probe-bit (m5d-tap-port-bit "winner" p) prior rx)
   (m5d-tap-public-argument-bit p prior)))
(defthmd m5d-tape-fitted-data-bit-is-old-winner-or-public-argument
 (let* ((env (s14-public-native-base 1 rx prior)) (done (m5d-kv-probe-bit "chip/service/done_Z" prior rx))
        (enable (m5d-kv-probe-bit "chip/service/n135_3" prior rx)))
  (implies (and (natp p) (< p 9) (bitp done) (equal enable 1) (m5d-tap-known-port :di p env) (m5d-tap-known-port :source p env))
     (equal (m5d-tap-data-bit p env) (m5d-tap-public-write-bit p prior rx))))
 :hints (("Goal" :use ((:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :di) (env (s14-public-native-base 1 rx prior)))
    (:instance m5d-certified-token-tape-address-enable-owner-and-data-pins (kind :source) (env (s14-public-native-base 1 rx prior)))
    (:instance m5d-tap-all-two (a (m5d-tap-reset-guard)) (b (m5d-kv-pre-pin "chip/service/n135_3")) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(m5d-tap-public-write-bit m5d-tap-known-port m5d-tap-checked-kind m5d-tap-port-check
     m5d-kv-probe-bit m5d-tap-data-bit m5d-tap-limited-projection m5d-tap-choose-one-public-bit
     m5d-tap-source-argument-is-the-old-public-parser m5d-tap-reset-guard-is-active
      (:e natp) (:e <) (:e member-equal) (:e bitp) (:e equal) car-cons cdr-cons svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun m5d-tap-public-store-word (n prior rx)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-tap-public-store-word (1- n) prior rx) (m5d-tap-public-write-bit (1- n) prior rx))))
(defthmd m5d-the-nine-native-tape-write-lanes-deliver-the-public-word
 (let* ((env (s14-public-native-base 1 rx prior)) (done (m5d-kv-probe-bit "chip/service/done_Z" prior rx))
        (enable (m5d-kv-probe-bit "chip/service/n135_3" prior rx)))
  (implies (and (natp n) (<= n 9) (bitp done) (equal enable 1) (m5d-tap-known-lanes :di n env) (m5d-tap-known-lanes :source n env))
     (equal (m5d-tap-written-word n env) (m5d-tap-public-store-word n prior rx))))
 :hints (("Goal" :induct (m5d-tap-down n)
    :in-theory (e/d (m5d-tap-down m5d-tap-written-word m5d-tap-public-store-word m5d-tap-known-lanes
                m5d-tape-fitted-data-bit-is-old-winner-or-public-argument)
        (m5d-kv-probe-bit m5d-tap-known-port s14-public-native-base m5d-tap-data-bit m5d-tap-public-write-bit 4vec-concat)))))

