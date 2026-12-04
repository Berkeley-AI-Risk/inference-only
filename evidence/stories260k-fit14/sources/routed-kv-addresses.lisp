(in-package "SV")
(include-book "routed-kv-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (defthmd m5d-kv-prior-terms-agree
  (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))
(local (defthmd m5d-kv-value-at-index
 (implies (and (natp i) (< i (len terms))) (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-kv-coord-read
 (implies (and (natp i) (< i 10))
  (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance m5d-kv-value-at-index (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (:instance m5d-kv-prior-terms-agree (rows *m5d-vg-cursor-fields*)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms)) (theory 'minimal-theory))))))
(local (defthmd m5d-kv-concrete-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                            4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-kv-concrete-less
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env) (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                         4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5d-kv-logic-and
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))
(local (defthmd m5d-kv-nth-cons-numeral
 (equal (nth n (cons a b)) (if (zp n) a (nth (1- n) b))) :hints (("Goal" :expand ((nth n (cons a b)))))))
(local (defthmd m5d-kv-old-indices
 (equal (car (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (nth 0 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
 :hints (("Goal" :in-theory (enable nth)))))
(local (defthmd m5d-kv-old-fault-index
 (equal (cadr (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (nth 1 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
 :hints (("Goal" :in-theory (enable nth)))))
(local (fgl::def-fgl-thm m5d-kv-store-width
 (implies (unsigned-byte-p 7 pos)
  (and (equal (nth 3 (s14-progress-decode 38 pos)) 32) (equal (nth 3 (s14-progress-decode 39 pos)) 32))) :rule-classes nil))
(local (defthmd m5d-kv-scheduled-store-index
 (implies (and (or (equal pc 38) (equal pc 39)) (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
          (< i 32))
 :hints (("Goal" :use (m5d-kv-store-width) :in-theory (e/d (s14-progress-domain) (s14-progress-decode))
           :do-not-induct t))))
(defthmd m5d-kv-actual-probe-is-in-the-original-board-half-clock
 (implies (svex-lookup name (cadr (s14-machine-tables)))
  (equal (m5d-kv-probe-bit name prior rx)
         (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
 :hints (("Goal" :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (rst 1)))
    :in-theory (union-theories '(m5d-kv-probe-bit m5d-kv-pre-pin
                                m5d-kv-specialization-respects-the-actual-native-parameter-environment)
                                (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-kv-four-true-terms
 (implies (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)
               (equal (svex-eval c env) 1) (equal (svex-eval d env) 1))
  (equal (svex-eval (m5d-vg-all (list a b c d)) env) 1))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-all m5d-kv-logic-and (:e bitp) car-cons cdr-cons
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))))))
(local (defthmd m5d-kv-running-precondition
 (let ((s (list 1 0 pc age i j k ell pos limit)) (env (s14-public-native-base 1 rx prior)))
  (implies (and (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx))
      (equal (svex-eval (m5d-kv-test-guard) env) 1)))
 :hints (("Goal" :use ((:instance m5d-kv-four-true-terms (env (s14-public-native-base 1 rx prior))
           (a (m5d-vg-test '=== (m5d-kv-pre-pin "chip/service/n216_7") 1))
           (b (m5d-vg-test '=== (nth 0 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 1))
           (c (m5d-vg-test '=== (nth 1 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 0)) (d (m5d-vg-range)))
         (:instance m5d-kv-coord-read (i 0) (env (s14-public-native-base 1 rx prior)))
         (:instance m5d-kv-coord-read (i 1) (env (s14-public-native-base 1 rx prior)))
         (:instance m5d-vg-every-scheduled-cursor-satisfies-the-native-range-guard
                                (env (s14-public-native-base 1 rx prior)))
         (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock (name "chip/service/n216_7")))
  :in-theory (union-theories '(m5d-kv-test-guard m5d-vg-uncancelled m5d-kv-probe-bit svex-rewrite-top-correct
       m5d-kv-four-true-terms m5d-kv-concrete-equality m5d-kv-old-indices m5d-kv-old-fault-index
       m5d-kv-coord-read m5d-vg-view-reads-the-actual-prior-registers m5d-kv-nth-cons-numeral
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e bitp) (:e m5d-vg-all) (:e natp)
       (:e <) (:e zp) (:e binary-+) car-cons cdr-cons (:e svex-lookup) (:e s14-machine-tables) (:e car) (:e cdr))
       (theory 'minimal-theory)) :do-not-induct t))))
(defun m5d-kv-write-selected (v bank pc age ell)
 (and (equal pc (if v 39 38)) (equal age 7) (equal bank (if (< ell 4) 0 1))))
(defun m5d-kv-row (ell pos i)
 (logapp 5 i (logapp 7 pos (loghead 2 ell))))
(local (defthmd m5d-kv-coordinate-when-known
 (implies (and (equal (m5d-vg-cursor-view env) s) (natp n) (< n 10))
   (equal (svex-eval (nth n (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth n s)))
 :hints (("Goal" :use ((:instance m5d-kv-coord-read (i n))) :in-theory (theory 'minimal-theory)))))
(local (defthmd m5d-kv-three-boolean-terms
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)) (bitp (svex-eval c env)))
  (equal (svex-eval (m5d-vg-all (list a b c)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1) (equal (svex-eval c env) 1)) 1 0)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-all m5d-kv-logic-and bitp car-cons cdr-cons
               svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))))))
(local (defthmd m5d-kv-expected-enable-in-coordinates
 (implies (and (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit))
               (integerp ell) (bitp bank))
  (equal (svex-eval (m5d-kv-enable-target v bank) env)
         (if (m5d-kv-write-selected v bank pc age ell) 1 0)))
 :hints (("Goal" :cases (v (equal bank 0))
   :use ((:instance m5d-kv-coordinate-when-known (n 2) (s (list 1 0 pc age i j k ell pos limit)))
         (:instance m5d-kv-coordinate-when-known (n 3) (s (list 1 0 pc age i j k ell pos limit)))
         (:instance m5d-kv-coordinate-when-known (n 7) (s (list 1 0 pc age i j k ell pos limit))))
   :in-theory (union-theories '(m5d-kv-enable-target m5d-kv-write-selected m5d-kv-three-boolean-terms
         m5d-kv-concrete-equality m5d-kv-concrete-less m5d-kv-nth-cons-numeral bitp (:e bitp) (:e natp)
         (:e <) (:e zp) (:e binary-+) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal))
          (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-kv-eval-concat
 (implies (member-equal w '(2 5 7))
  (equal (svex-eval (svex-call 'concat (list w a b)) env)
         (4vec-concat w (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-kv-concat-integer
 (implies (and (natp w) (integerp a) (integerp b))
          (equal (4vec-concat w a b) (logapp w a b)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)))))
(local (defthmd m5d-kv-expected-row-in-coordinates
 (implies (and (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit))
               (integerp i) (integerp pos) (integerp ell))
  (equal (svex-eval (m5d-kv-address-target) env) (m5d-kv-row ell pos i)))
 :hints (("Goal" :use ((:instance m5d-kv-coordinate-when-known (n 4) (s (list 1 0 pc age i j k ell pos limit)))
         (:instance m5d-kv-coordinate-when-known (n 7) (s (list 1 0 pc age i j k ell pos limit)))
         (:instance m5d-kv-coordinate-when-known (n 8) (s (list 1 0 pc age i j k ell pos limit))))
   :in-theory (union-theories '(m5d-kv-address-target m5d-kv-row s14-public-limit-term m5d-kv-eval-concat
        m5d-kv-concat-integer m5d-kv-nth-cons-numeral (:e member-equal) (:e natp) (:e <) (:e zp) (:e binary-+)
        (:e integerp) (:t logapp) (:t loghead) bitops::logapp-of-j-0 svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-kv-domain-types
 (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (integerp i) (integerp pos) (integerp ell)))
 :hints (("Goal" :in-theory (e/d (s14-progress-domain unsigned-byte-p) (s14-progress-decode)) :do-not-induct t))))
(defun m5d-kv-port-typing (v bank prior rx)
 (let ((env (s14-public-native-base 1 rx prior)))
  (and (svex-env-boolmasks-ok env (m5d-kv-port-mask v bank :enable))
       (svex-env-boolmasks-ok env (m5d-kv-port-mask v bank :location))
       (svex-env-boolmasks-ok env (m5d-kv-port-mask v 0 :address)))))
(defthmd m5d-physical-kv-port-authorizes-only-its-scheduled-store
 (let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (booleanp v) (bitp bank) (equal (m5d-vg-cursor-view prior) s)
    (s14-progress-domain s) (m5d-vg-uncancelled prior rx) (m5d-kv-port-typing v bank prior rx))
   (equal (m5d-kv-probe-bit (m5d-kv-contact-enable v bank) prior rx)
          (if (m5d-kv-write-selected v bank pc age ell) 1 0))))
 :hints (("Goal" :use (m5d-kv-running-precondition m5d-kv-domain-types
      (:instance m5d-kv-expected-enable-in-coordinates (env (s14-public-native-base 1 rx prior)))
      (:instance m5d-kv-all-physical-address-and-enable-ports (kind :enable) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-kv-certified-buses m5d-kv-port-typing m5d-kv-probe-bit
          m5d-vg-view-reads-the-actual-prior-registers (:e member-equal) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-kv-actual-store-has-five-bit-lane
 (implies (and (m5d-kv-write-selected v bank pc age ell)
               (s14-progress-domain (list 1 0 pc age i j k ell pos limit))) (< i 32))
 :hints (("Goal" :cases (v) :use (m5d-kv-scheduled-store-index)
     :in-theory (union-theories '(m5d-kv-write-selected) (theory 'minimal-theory))))))
(local (defthmd m5d-kv-location-qualified
 (let ((s (list 1 0 pc age i j k ell pos limit)) (env (s14-public-native-base 1 rx prior)))
  (implies (and (bitp bank) (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s)
    (m5d-vg-uncancelled prior rx) (m5d-kv-write-selected v bank pc age ell))
   (equal (svex-eval (car (m5d-kv-certified-buses v bank :location)) env) 1)))
 :hints (("Goal" :use (m5d-kv-actual-store-has-five-bit-lane m5d-kv-domain-types m5d-kv-running-precondition
      (:instance m5d-kv-expected-enable-in-coordinates (env (s14-public-native-base 1 rx prior)))
      (:instance m5d-kv-coordinate-when-known (n 4) (s (list 1 0 pc age i j k ell pos limit)) (env (s14-public-native-base 1 rx prior)))
      (:instance m5d-kv-three-boolean-terms (env (s14-public-native-base 1 rx prior)) (a (m5d-kv-test-guard))
          (b (m5d-kv-enable-target v bank)) (c (m5d-vg-test '< (nth 4 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) 32))))
   :in-theory (union-theories '(m5d-kv-certified-buses m5d-vg-view-reads-the-actual-prior-registers m5d-kv-concrete-less
       m5d-kv-nth-cons-numeral (:e natp) (:e bitp) (:e integerp) (:e <) (:e zp) (:e binary-+)
       svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons (:e equal))
     (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5d-physical-kv-write-selects-the-scheduled-row
 (let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (booleanp v) (bitp bank) (equal (m5d-vg-cursor-view prior) s)
    (s14-progress-domain s) (m5d-vg-uncancelled prior rx) (m5d-kv-port-typing v bank prior rx)
    (m5d-kv-write-selected v bank pc age ell))
   (equal (m5d-kv-fitted-address v prior rx) (m5d-kv-row ell pos i))))
 :hints (("Goal" :use (m5d-kv-location-qualified m5d-kv-domain-types
      (:instance m5d-kv-expected-row-in-coordinates (env (s14-public-native-base 1 rx prior)))
      (:instance m5d-kv-all-physical-address-and-enable-ports (kind :location)
                  (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-kv-certified-buses m5d-kv-port-typing m5d-kv-fitted-address
          m5d-vg-view-reads-the-actual-prior-registers (:e member-equal) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-kv-board-low (prior rx)
 (mv-let (low pins) (s14-native-half-clock prior 0 1 rx nil) (declare (ignore low)) pins))
(defun m5d-kv-named-bits-present (name n)
 (if (zp n) t (and (svex-lookup (m5d-kv-contact-bit name (1- n)) (cadr (s14-machine-tables)))
                   (m5d-kv-named-bits-present name (1- n)))))
(assert-event (and (m5d-kv-named-bits-present "result" 16) (m5d-kv-named-bits-present "kc_wa" 14)
                   (m5d-kv-named-bits-present "vc_wa" 14)))
(local (defthmd m5d-kv-known-named-bit
 (implies (and (natp i) (natp n) (< i n) (m5d-kv-named-bits-present name n))
  (svex-lookup (m5d-kv-contact-bit name i) (cadr (s14-machine-tables))))
 :hints (("Goal" :induct (m5d-kv-named-bits-present name n)
   :in-theory (e/d (m5d-kv-named-bits-present) (s14-machine-tables m5d-kv-contact-bit svex-lookup))))))
(defthmd m5d-kv-data-is-the-original-pre-edge-result-bit
 (implies (and (natp plane) (< plane 16))
  (equal (m5d-kv-probe-bit (m5d-kv-contact-bit "result" plane) prior rx)
    (svex-env-lookup (m5d-kv-contact-bit "result" plane) (m5d-kv-board-low prior rx))))
 :hints (("Goal" :use ((:instance m5d-kv-known-named-bit (name "result") (n 16) (i plane)))
   :in-theory (union-theories '(m5d-kv-board-low m5d-kv-actual-probe-is-in-the-original-board-half-clock
                  (:e m5d-kv-named-bits-present) (:e natp)) (theory 'minimal-theory)) :do-not-induct t)))
(defun m5d-kv-word-on-original-pins (name n pins)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-kv-word-on-original-pins name (1- n) pins)
                             (svex-env-lookup (m5d-kv-contact-bit name (1- n)) pins))))
(local (defthmd m5d-kv-concat-variable-width
 (implies (natp w)
  (equal (svex-eval (svex-call 'concat (list w a b)) env)
         (4vec-concat w (svex-eval a env) (svex-eval b env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))
(local (defthmd m5d-kv-observed-packed-bus
 (implies (m5d-kv-named-bits-present name n)
  (equal (svex-eval (m5d-kv-pre-word name n) (s14-public-native-base 1 rx prior))
     (m5d-kv-word-on-original-pins name n (m5d-kv-board-low prior rx))))
 :hints (("Goal" :induct (m5d-kv-named-bits-present name n)
   :in-theory (e/d (m5d-kv-named-bits-present m5d-kv-word-on-original-pins m5d-kv-pre-word
                    m5d-kv-concat-variable-width m5d-kv-board-low m5d-kv-probe-bit m5d-kv-pre-pin
                    m5d-kv-specialization-respects-the-actual-native-parameter-environment
                    m5d-vg-probe-is-the-real-low-half-clock-contact)
                  (s14-machine-tables s14-native-half-clock svex-eval m5d-kv-contact-bit
                       m5d-vg-contact s14-public-native-base m5d-kv-specialize svex-call svex-lookup))))))
(defthmd m5d-routed-kv-address-is-the-original-14-bit-board-sample
 (implies (and (booleanp v) (svex-env-boolmasks-ok (s14-public-native-base 1 rx prior) (m5d-kv-port-mask v 0 :address)))
  (equal (m5d-kv-fitted-address v prior rx)
     (m5d-kv-word-on-original-pins (if v "vc_wa" "kc_wa") 14 (m5d-kv-board-low prior rx))))
 :hints (("Goal" :cases (v) :use ((:instance m5d-kv-all-physical-address-and-enable-ports
                  (bank 0) (kind :address) (env (s14-public-native-base 1 rx prior))))
  :in-theory (union-theories '(m5d-kv-certified-buses m5d-kv-port-address m5d-kv-fitted-address
    svex-rewrite-top-correct m5d-kv-observed-packed-bus (:e m5d-kv-named-bits-present)
    svex-eval-of-quoted (:e bitp) (:e member-equal) (:e svex-kind) (:e svex-quote->val) (:e equal) car-cons cdr-cons)
    (theory 'minimal-theory)) :do-not-induct t)))

