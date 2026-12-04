(in-package "SV")
(include-book "native-cursor-advance" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd m5d-vg-low-env
 (equal (svex-alist-eval '(("core_clk" . 0)) env) '(("core_clk" . 0)))
 :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval)))))
(defthmd m5d-vg-probe-is-the-real-low-half-clock-contact
 (implies (svex-lookup name (cadr (s14-machine-tables)))
    (equal (svex-eval (m5d-vg-contact name) (s14-public-native-base rst rx prior))
           (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-contact s14-public-native-base s14-public-base-env
  s14-native-half-clock svex-eval-of-svex-compose svex-rewrite-top-correct m5d-vg-low-env
  svex-env-lookup-of-svex-alist-eval acons car-cons cdr-cons binary-append mv-nth (:e mv-nth)
  (:e zp) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
 :do-not-induct t)))
(local (defthmd m5d-vg-append-lookup
 (equal (hons-assoc-equal k (append a b)) (or (hons-assoc-equal k a) (hons-assoc-equal k b)))
 :hints (("Goal" :induct (append a b)))))
(defun m5d-vg-physical-delay-keys-p (rows)
 (if (endp rows) t
  (let ((key (s14-public-register-key (cadar rows))))
   (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
        (not (hons-assoc-equal key (cadddr (s14-machine-tables))))
        (member-equal (caddar rows) '(1 3 7 8 9))
        (m5d-vg-physical-delay-keys-p (cdr rows))))))
(local (defthmd m5d-vg-preexisting-delayed-bits
 (implies (and (svar-p key) (not (equal key "service_rst_n")) (not (equal key "uart_rx_d"))
          (not (hons-assoc-equal key (cadddr (s14-machine-tables)))))
   (equal (svex-env-lookup key (s14-public-native-base rst rx prior)) (svex-env-lookup key prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-native-base s14-public-base-env svex-env-lookup m5d-vg-append-lookup
     hons-get hons-assoc-equal hons-equal svar-fix-when-svar-p car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-vg-truncated-evaluation
 (implies (member-equal w '(1 3 7 8 9)) (equal (svex-eval (s14-public-limit-term w rhs) env)
                            (4vec-concat w (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5d-vg-var-lookup
 (equal (svex-eval (svex-var v) env) (svex-env-lookup v env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5d-vg-all-prior-registers
 (implies (m5d-vg-physical-delay-keys-p rows)
  (equal (s14-public-read-fields rows (s14-public-native-base rst rx prior)) (s14-public-read-fields rows prior)))
 :hints (("Goal" :induct (m5d-vg-physical-delay-keys-p rows)
    :in-theory (union-theories '(m5d-vg-physical-delay-keys-p s14-public-read-fields
        s14-public-previous-term m5d-vg-truncated-evaluation m5d-vg-var-lookup m5d-vg-preexisting-delayed-bits
        car-cons cdr-cons) (theory 'minimal-theory))))))
(defthmd m5d-vg-view-reads-the-actual-prior-registers
 (equal (m5d-vg-cursor-view (s14-public-native-base rst rx prior)) (m5d-vg-cursor-view prior))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-cursor-view m5d-vg-all-prior-registers
     (:e m5d-vg-physical-delay-keys-p)) (theory 'minimal-theory)))))

(local (defthmd m5d-vg-old-terms-agree
 (equal (svexlist-eval (m5d-vg-prior-terms rows) env) (s14-public-read-fields rows env))
 :hints (("Goal" :induct (m5d-vg-prior-terms rows)
   :in-theory (e/d (m5d-vg-prior-terms s14-public-read-fields svexlist-eval) (s14-public-previous-term))))))

(local (defthmd m5d-vg-nth-of-expressions
 (implies (and (natp i) (< i (len terms)))
    (equal (svex-eval (nth i terms) env) (nth i (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth i terms) :in-theory (enable svexlist-eval nth)))))
(local (defthmd m5d-vg-decoded-environment
 (equal (svex-alist-eval (m5d-vg-decoder-bindings) env)
        (list (cons "pc" (nth 2 (m5d-vg-cursor-view env))) (cons "pos" (nth 8 (m5d-vg-cursor-view env)))))
 :hints (("Goal"
  :use ((:instance m5d-vg-old-terms-agree (rows *m5d-vg-cursor-fields*)))
  :in-theory (union-theories '(m5d-vg-decoder-bindings m5d-vg-cursor-view svex-alist-eval m5d-vg-nth-of-expressions
                   m5d-vg-old-terms-agree (:e len) (:e m5d-vg-prior-terms) (:e natp) (:e <)
                   car-cons cdr-cons (:e svar-p) (:e svex-alist-eval) (:e svar-fix)) (theory 'minimal-theory))
  :do-not-induct t))))
(local (defthmd m5d-vg-decoded-physical-prior
 (equal (svexlist-eval (m5d-vg-decoder) env)
        (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env))))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-decoder svexlist-eval-of-svexlist-subst
                                  m5d-vg-decoded-environment s14-progress-decode) (theory 'minimal-theory))))))

(local (defthmd m5d-vg-equal-values
 (equal (svex-eval (m5d-vg-test '=== a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                                    4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd m5d-vg-less-values
 (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
   (equal (svex-eval (m5d-vg-test '< a b) env)
          (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                                    4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-concat bool->vec)))))
(local (defthmd m5d-vg-true-implication
 (implies (and (bitp (svex-eval a env)) (or (equal (svex-eval a env) 0) (equal (svex-eval b env) 1)))
   (equal (svex-eval (m5d-vg-imp a b) env) 1))
 :hints (("Goal" :in-theory (enable m5d-vg-imp svex-eval svexlist-eval svex-apply 4vec-? 3vec-? bitp)))))
(local (defthmd m5d-vg-boolean-and
 (implies (and (bitp (svex-eval a env)) (bitp (svex-eval b env)))
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (if (and (equal (svex-eval a env) 1) (equal (svex-eval b env) 1)) 1 0)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-bitand bitp)))))
(local (defthmd m5d-vg-prior-term-at-index
 (implies (and (natp i) (< i 10))
  (equal (svex-eval (nth i (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) env) (nth i (m5d-vg-cursor-view env))))
 :hints (("Goal" :use ((:instance m5d-vg-nth-of-expressions (terms (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (:instance m5d-vg-old-terms-agree (rows *m5d-vg-cursor-fields*)))
     :in-theory (union-theories '(m5d-vg-cursor-view (:e len) (:e m5d-vg-prior-terms)) (theory 'minimal-theory))))))
(local (defthmd m5d-vg-decode-term-at-index
 (implies (and (natp i) (< i 7))
  (equal (svex-eval (nth i (m5d-vg-decoder)) env)
         (nth i (s14-progress-decode (nth 2 (m5d-vg-cursor-view env)) (nth 8 (m5d-vg-cursor-view env))))))
 :hints (("Goal" :use ((:instance m5d-vg-nth-of-expressions (terms (m5d-vg-decoder))) m5d-vg-decoded-physical-prior)
     :in-theory (union-theories '((:e len) (:e m5d-vg-decoder)) (theory 'minimal-theory))))))
(defun m5d-vg-range-terms (pc age i j k ell pos limit op ni nj nk)
 (let ((short (m5d-vg-all (list (m5d-vg-test '=== (m5d-vg-test '=== op 9) 0)
                                (m5d-vg-test '=== (m5d-vg-test '=== op 11) 0)))))
  (m5d-vg-all (list (m5d-vg-test '< pc 104) (m5d-vg-imp short (m5d-vg-test '< age 8))
      (m5d-vg-test '< i ni) (m5d-vg-test '< j nj) (m5d-vg-test '< k nk) (m5d-vg-test '< ell 5)
      (m5d-vg-test '=== (m5d-vg-test '< limit pos) 0)))))
(local (defthmd m5d-vg-range-field-bindings
 (b* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)) (dec (m5d-vg-decoder)))
   (equal (m5d-vg-range) (m5d-vg-range-terms (nth 2 old) (nth 3 old) (nth 4 old) (nth 5 old)
       (nth 6 old) (nth 7 old) (nth 8 old) (nth 9 old) (nth 0 dec) (nth 3 dec) (nth 4 dec) (nth 5 dec))))
 :hints (("Goal" :in-theory (union-theories '((:e m5d-vg-range) (:e m5d-vg-range-terms) (:e m5d-vg-prior-terms)
                    (:e nth) (:e m5d-vg-decoder)) (theory 'minimal-theory))))))
(local (defthmd m5d-vg-range-numerical
 (b* ((pc (svex-eval pcx env)) (age (svex-eval agex env))
      (i (svex-eval ix env)) (j (svex-eval jx env)) (k (svex-eval kx env)) (ell (svex-eval ellx env))
      (pos (svex-eval posx env)) (limit (svex-eval limitx env)) (op (svex-eval opx env))
      (ni (svex-eval nix env)) (nj (svex-eval njx env)) (nk (svex-eval nkx env)))
  (implies (and (integerp pc) (integerp age) (integerp i) (integerp j) (integerp k) (integerp ell)
                (integerp pos) (integerp limit) (integerp ni) (integerp nj) (integerp nk)
                (< pc 104) (or (equal op 9) (equal op 11) (< age 8))
                (< i ni) (< j nj) (< k nk) (< ell 5) (<= pos limit))
    (equal (svex-eval (m5d-vg-range-terms pcx agex ix jx kx ellx posx limitx opx nix njx nkx) env) 1)))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-range-terms m5d-vg-all m5d-vg-boolean-and m5d-vg-less-values
     m5d-vg-equal-values m5d-vg-true-implication (:e bitp) bitp (:e equal) car-cons cdr-cons
     (:e m5d-vg-all) svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-vg-domain-numerical-bounds
 (let ((dec (s14-progress-decode pc pos)))
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
   (and (integerp pc) (integerp age) (integerp i) (integerp j) (integerp k) (integerp ell)
       (integerp pos) (integerp limit) (integerp (nth 3 dec)) (integerp (nth 4 dec)) (integerp (nth 5 dec))
       (< pc 104) (or (equal (nth 0 dec) 9) (equal (nth 0 dec) 11) (< age 8))
       (< i (nth 3 dec)) (< j (nth 4 dec)) (< k (nth 5 dec)) (< ell 5) (<= pos limit))))
 :hints (("Goal" :use (m5d-fitted-ports-are-legal)
  :in-theory (e/d (s14-progress-domain m5d-decode-port-p unsigned-byte-p) (s14-progress-decode))
  :do-not-induct t))))
(local (defthmd m5d-vg-nth-cons
 (equal (nth n (cons a b)) (if (zp n) a (nth (1- n) b)))
 :hints (("Goal" :expand ((nth n (cons a b)))))))
(defthmd m5d-vg-every-scheduled-cursor-satisfies-the-native-range-guard
 (implies (and (equal (m5d-vg-cursor-view env) (list 1 0 pc age i j k ell pos limit))
               (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
          (equal (svex-eval (m5d-vg-range) env) 1))
 :hints (("Goal" :use (m5d-vg-domain-numerical-bounds
       (:instance m5d-vg-range-numerical
         (pcx (nth 2 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (agex (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (ix (nth 4 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (jx (nth 5 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (kx (nth 6 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (ellx (nth 7 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (posx (nth 8 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (limitx (nth 9 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
         (opx (nth 0 (m5d-vg-decoder)))
         (nix (nth 3 (m5d-vg-decoder)))
         (njx (nth 4 (m5d-vg-decoder)))
         (nkx (nth 5 (m5d-vg-decoder)))))
      :in-theory (union-theories '(m5d-vg-range-field-bindings m5d-vg-prior-term-at-index m5d-vg-decode-term-at-index
        (:e natp) (:e <) m5d-vg-nth-cons car-cons cdr-cons (:e nth) (:e zp)
        (:e binary-+) (:e consp) (:e cdr) (:e car) (:e equal)) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t)))
(defun m5d-vg-live-fields (rst enable busy fault range healthy)
 (m5d-vg-all (list (s14-public-limit-term 1 rst) (m5d-vg-test '=== enable 1)
                   (m5d-vg-test '=== busy 1) (m5d-vg-test '=== fault 0) range healthy)))
(local (defthmd m5d-vg-live-fields-correct
 (implies (and (equal (svex-eval rst env) 1) (equal (svex-eval enable env) 1)
             (equal (svex-eval busy env) 1) (equal (svex-eval fault env) 0)
             (equal (svex-eval range env) 1) (equal (svex-eval healthy env) 1))
    (equal (svex-eval (m5d-vg-live-fields rst enable busy fault range healthy) env) 1))
 :hints (("Goal" :in-theory (union-theories '(m5d-vg-live-fields m5d-vg-all m5d-vg-boolean-and m5d-vg-equal-values
        m5d-vg-truncated-evaluation (:e member-equal) (:e 4vec-concat) (:e equal) (:e bitp) car-cons cdr-cons
        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e m5d-vg-all)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t))))
(local (defthmd m5d-vg-live-fields-are-native
 (let ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
  (equal (m5d-vg-running) (svex-rewrite-top (m5d-vg-live-fields (svex-var "service_rst_n")
        (m5d-vg-contact "chip/service/n216_7") (nth 0 old) (nth 1 old)
        (m5d-vg-range) (m5d-vg-arithmetic-healthy)))))
 :hints (("Goal" :in-theory (union-theories '((:e m5d-vg-running) (:e svex-rewrite-top)
                 (:e m5d-vg-live-fields) (:e svex-var) (:e m5d-vg-contact) (:e m5d-vg-prior-terms)
                 (:e nth) (:e m5d-vg-range) (:e m5d-vg-arithmetic-healthy)) (theory 'minimal-theory))))))
(local (defthmd m5d-vg-reset-pin-in-generic-env
 (implies (bitp rst) (equal (svex-env-lookup "service_rst_n" (s14-public-base-env rst rx params prior)) rst))
 :hints (("Goal" :in-theory (enable bitp s14-public-base-env svex-env-lookup) :do-not-induct t))))
(local (defthmd m5d-vg-reset-input
 (implies (bitp rst)
   (equal (svex-eval (svex-var "service_rst_n") (s14-public-native-base rst rx prior)) rst))
 :hints (("Goal" :use ((:instance m5d-vg-reset-pin-in-generic-env (params (cadddr (s14-machine-tables)))))
  :in-theory (union-theories '(s14-public-native-base m5d-vg-var-lookup) (theory 'minimal-theory)) :do-not-induct t))))
(defun m5d-vg-uncancelled (prior rx)
 (mv-let (low contacts) (s14-native-half-clock prior 0 1 rx nil)
   (declare (ignore low)) (equal (svex-env-lookup "chip/service/n216_7" contacts) 1)))
(defun m5d-vg-healthy-contacts (prior rx)
 (equal (svex-eval (m5d-vg-arithmetic-healthy) (s14-public-native-base 1 rx prior)) 1))
(defthmd m5d-vg-reached-inputs-enable-the-certified-native-edge
 (let ((base (s14-public-native-base 1 rx prior)) (s (list 1 0 pc age i j k ell pos limit)))
   (implies (and (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s)
                 (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx))
            (equal (svex-eval (m5d-vg-running) base) 1)))
 :hints (("Goal" :use ((:instance m5d-vg-every-scheduled-cursor-satisfies-the-native-range-guard
                         (env (s14-public-native-base 1 rx prior)))
             (:instance m5d-vg-probe-is-the-real-low-half-clock-contact (name "chip/service/n216_7") (rst 1))
             (:instance m5d-vg-live-fields-correct (env (s14-public-native-base 1 rx prior))
                (rst (svex-var "service_rst_n")) (enable (m5d-vg-contact "chip/service/n216_7"))
                (busy (nth 0 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
                (fault (nth 1 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
                (range (m5d-vg-range)) (healthy (m5d-vg-arithmetic-healthy))))
    :in-theory (union-theories '(m5d-vg-uncancelled m5d-vg-healthy-contacts m5d-vg-live-fields-are-native
       svex-rewrite-top-correct m5d-vg-view-reads-the-actual-prior-registers m5d-vg-prior-term-at-index
       m5d-vg-reset-input m5d-vg-nth-cons (:e m5d-vg-contact) (:e s14-machine-tables) (:e svex-lookup)
       (:e bitp) (:e natp) (:e <) (:e nth) (:e zp) (:e cdr) (:e car) car-cons cdr-cons (:e binary-+))
      (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
 (b* ((s (list 1 0 pc age i j k ell pos limit))
      (next (m5d-vg-cursor-view (s14-public-native-high prior 1 rx)))
      (before (acl2::m5d-logical-cursor s)) (after (acl2::m5d-logical-cursor next)))
   (implies (and (bitp rx) (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s)
                 (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                 (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx))
     (and (equal next (acl2::m5d-pc-target pc age i j k ell pos limit))
          (equal after (acl2::m5d-next-program-cursor before))
          (equal (acl2::m5d-clock-budget after) (1- (acl2::m5d-clock-budget before))))))
 :hints (("Goal" :use (m5d-vg-reached-inputs-enable-the-certified-native-edge
              (:instance m5d-native-half-clock-advances-m1-and-decrements-the-deadline (rst 1)))
    :in-theory (union-theories '(m5d-vg-view-reads-the-actual-prior-registers (:e bitp)) (theory 'minimal-theory))
    :do-not-induct t)))

