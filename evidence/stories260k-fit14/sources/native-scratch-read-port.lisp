; The compiled board's scratch read outputs are the old full four-valued RAM
; bits at the sampled address when RE is asserted, or the retained prior Q.
; Both rising register state and the following named physical contact are bound.
(in-package "SV")

(include-book "native-scratch-write-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "routed-kv-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(defun s14-scratch-read-target-path (bank width bit)
 (if (eql width 4)
  (cons "core" (concatenate 'string (str::downcase-string (symbol-name bank)) "_q"))
  (s14-native-scratch-path bank (floor (nfix bit) width) "bp_reg_sync")))

(defun s14-scratch-physical-bit-term (bit x)
 (svex-rewrite-top (s14-public-limit-term 1 (svex-call 'rsh (list bit x)))))

(defun s14-scratch-read-native-next (bank w bit)
 (let ((target (s14-scratch-read-target-path bank w bit)) (offset (if (eql w 4) bit (mod bit w))))
  (s14-scratch-physical-bit-term offset (m5d-kv-specialize (s14-public-register-form target)))))

(defun s14-scratch-read-prior-q (bank w bit)
 (let ((target (s14-scratch-read-target-path bank w bit)) (offset (if (eql w 4) bit (mod bit w))))
  (s14-scratch-physical-bit-term offset (svex-var (s14-public-register-key target)))))

(defun s14-scratch-port-read-q (bank bit)
 (m5d-kv-pre-pin (nth bit (nth 6 (s14-native-scratch-row bank)))))

(defun s14-scratch-read-captured-base (bank w)
 (let* ((x (s14-scratch-read-native-next bank w 0)) (gate (caddr x)) (part (caddr gate)))
    (cadr part)))

(defun s14-scratch-read-expected-bit (bank w bit)
 (let* ((row (s14-native-scratch-row bank)) (re (m5d-kv-pre-pin (nth 2 row)))
        (cell (floor (nfix bit) w)) (plane (if (eql w 4) (mod bit 4) 0))
        (old-m (s14-native-scratch-raw-old bank cell w plane)) (base (s14-scratch-read-captured-base bank w))
        (offset (if (eql w 4) 0 (mod bit w))) (index (s14-native-scratch-write-index base offset))
        (target (s14-scratch-read-target-path bank w bit)) (old-q (svex-var (s14-public-register-key target)))
        (qoffset (if (equal w 4) bit (mod bit w)))
        (qbit (if (zp qoffset) old-q (svex-call 'rsh (list qoffset old-q))))
        (word (svex-call 'concat (list (s14-native-scratch-cell-limit w) old-m (svex-quote (4vec-x)))))
        (i (svex-call 'partsel (list index 1 word))))
   (svex-rewrite-top (s14-public-limit-term 1 (svex-call '?* (list re i qbit))))))

(defun s14-scratch-all-native-read-bits (bank w n)
 (if (zp n) t
  (let ((i (1- n)))
   (and (hons-equal (s14-scratch-read-native-next bank w i) (s14-scratch-read-expected-bit bank w i))
        (hons-equal (s14-scratch-read-prior-q bank w i) (s14-scratch-port-read-q bank i))
        (s14-scratch-all-native-read-bits bank w (1- n))))))

(local (defthmd s14-native-scratch-leaf-difference-meaning
 (equal (svex-eval (s14-native-scratch-leaf-difference a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 0 1))
 :hints (("Goal" :in-theory (enable s14-native-scratch-leaf-difference s14-public-limit-term
      svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-concat bool->vec)))))

(defun s14-scratch-read-labelled-base (bank width)
 (let* ((row (s14-native-scratch-row bank)) (aw (len (nth 4 row)))
        (raw (str::downcase-string (symbol-name bank)))
        (wa (svex-rewrite-top (m5d-kv-pre-word (concatenate 'string raw "_ra") aw)))
        (shift (case width (16 4) (32 5) (otherwise 0))))
  (if (eql shift 0) wa (svex-rewrite-top (svex-call 'concat (list shift 0 wa))))))

(defun s14-scratch-read-address-miter (bank w)
 (s14-native-scratch-leaf-difference (s14-scratch-read-captured-base bank w) (s14-scratch-read-labelled-base bank w)))

(defun s14-scratch-read-route-works (bank w env)
 (equal (svex-eval (s14-scratch-read-captured-base bank w) env)
        (svex-eval (s14-scratch-read-labelled-base bank w) env)))

(local (defthm s14-scratch-read-masks-empty (svex-env-boolmasks-ok env nil)
 :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local (defthmd s14-scratch-read-address-proof-gives-pin-equality
 (implies (s14-snapshot-verified-proof (s14-scratch-read-address-miter bank w) nil p) (s14-scratch-read-route-works bank w env))
 :hints (("Goal" :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
             (term (s14-scratch-read-address-miter bank w)) (bools nil) (proof p)))
    :in-theory (union-theories '(s14-scratch-read-address-miter s14-scratch-read-route-works
           s14-native-scratch-leaf-difference-meaning s14-scratch-read-masks-empty (:e svar-boolmasks-p) (:e equal))
       (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-read-check-addrs (rows)
 (declare (xargs :mode :program))
 (if (endp rows) nil
  (let* ((k (caar rows)) (w (caddar rows)) (p (s14-scratch-write-proof (s14-scratch-read-address-miter k w)))
     (name (acl2::packn-pos (list 's14-routed- k '-read-address) 's14-scratch-read-route-works)))
  (cons `(local (defthm ,name (s14-scratch-read-route-works ,k ,w env)
     :hints (("Goal" :use ((:instance s14-scratch-read-address-proof-gives-pin-equality (bank ,k) (w ,w) (p ',p)))
       :in-theory (union-theories '((:e s14-snapshot-verified-proof) (:e s14-scratch-read-address-miter))
        (theory 'minimal-theory))))))
   (s14-scratch-read-check-addrs (cdr rows))))))

(make-event (value (cons 'progn (s14-scratch-read-check-addrs acl2::*s14-scratch-layout*))))

(defthmd s14-every-native-scratch-read-address-is-the-sampled-named-physical-bus
 (let ((row (assoc-eq bank acl2::*s14-scratch-layout*)))
  (implies row (s14-scratch-read-route-works bank (caddr row) env)))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e equal) (:e consp)
 s14-routed-x-read-address s14-routed-n-read-address s14-routed-q-read-address s14-routed-k-read-address
 s14-routed-v-read-address s14-routed-out-read-address s14-routed-score-read-address s14-routed-prob-read-address
 s14-routed-max-read-address s14-routed-sum-read-address s14-routed-att-read-address s14-routed-gate-read-address
 s14-routed-up-read-address s14-routed-logit-read-address) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-visible-rows-checked (rows)
 (if (endp rows) t
    (and (s14-scratch-all-native-read-bits (caar rows) (caddar rows) (cadddr (car rows)))
         (s14-scratch-visible-rows-checked (cdr rows)))))

(assert-event (s14-scratch-visible-rows-checked acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-visible-bit-at
 (implies (and (s14-scratch-all-native-read-bits bank w n) (natp n) (natp bit) (< bit n))
    (and (equal (s14-scratch-read-native-next bank w bit) (s14-scratch-read-expected-bit bank w bit))
         (equal (s14-scratch-read-prior-q bank w bit) (s14-scratch-port-read-q bank bit))))
 :hints (("Goal" :induct (s14-scratch-all-native-read-bits bank w n)
    :in-theory (e/d (s14-scratch-all-native-read-bits)
    (s14-scratch-read-native-next s14-scratch-read-expected-bit s14-scratch-read-prior-q s14-scratch-port-read-q))))))

(local (defthmd s14-scratch-visible-row-at
 (let ((r (assoc-eq bank rows)))
  (implies (and (s14-scratch-visible-rows-checked rows) r)
    (s14-scratch-all-native-read-bits bank (caddr r) (cadddr r))))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-visible-rows-checked assoc-equal)
  (s14-scratch-all-native-read-bits))))))

(local (defthm s14-scratch-bank-size-positive
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*))) (implies r (and (natp (cadddr r)) (posp (caddr r)))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e natp) (:e posp))
                          (theory 'minimal-theory))))))

(defun s14-scratch-visible-bitp (bank bit)
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*))) (and r (natp bit) (< bit (cadddr r)))))

(defthmd s14-every-registered-visible-scratch-bit-has-the-physical-read-and-hold-cones
 (let ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (implies (s14-scratch-visible-bitp bank bit)
   (and (equal (s14-scratch-read-native-next bank w bit) (s14-scratch-read-expected-bit bank w bit))
        (equal (s14-scratch-read-prior-q bank w bit) (s14-scratch-port-read-q bank bit)))))
 :hints (("Goal" :use ((:instance s14-scratch-visible-row-at (rows acl2::*s14-scratch-layout*))
    (:instance s14-scratch-visible-bit-at (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
                                     (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
  :in-theory (union-theories '(s14-scratch-visible-bitp s14-scratch-bank-size-positive
      (:e s14-scratch-visible-rows-checked)) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-read-step-from-base (bank w bit base)
 (let* ((row (s14-native-scratch-row bank)) (re (m5d-kv-pre-pin (nth 2 row)))
        (cell (floor (nfix bit) w)) (plane (if (eql w 4) (mod bit 4) 0))
        (old-m (s14-native-scratch-raw-old bank cell w plane))
        (offset (if (eql w 4) 0 (mod bit w))) (index (s14-native-scratch-write-index base offset))
        (target (s14-scratch-read-target-path bank w bit)) (old-q (svex-var (s14-public-register-key target)))
        (qoffset (if (equal w 4) bit (mod bit w)))
        (qbit (if (zp qoffset) old-q (svex-call 'rsh (list qoffset old-q))))
        (word (svex-call 'concat (list (s14-native-scratch-cell-limit w) old-m (svex-quote (4vec-x)))))
        (i (svex-call 'partsel (list index 1 word))))
   (svex-rewrite-top (s14-public-limit-term 1 (svex-call '?* (list re i qbit))))))

(local (defthmd s14-scratch-index-addend-equality
 (implies (equal (svex-eval a env) (svex-eval b env))
   (equal (svex-eval (s14-native-scratch-write-index a i) env) (svex-eval (s14-native-scratch-write-index b i) env)))
 :hints (("Goal" :in-theory (e/d (s14-native-scratch-write-index s14-native-scratch-sdp-addr-term
        s14-public-limit-term svex-eval svexlist-eval svex-apply) (4vec-concat 4vec-plus)) :do-not-induct t))))

(local (defthmd s14-scratch-read-step-captured-definition
 (equal (s14-scratch-read-expected-bit bank w bit)
        (s14-scratch-read-step-from-base bank w bit (s14-scratch-read-captured-base bank w)))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-read-expected-bit s14-scratch-read-step-from-base)
                                     (theory 'minimal-theory))))))

(local (defthmd s14-scratch-read-value-respects-the-address
 (implies (equal (svex-eval a env) (svex-eval b env))
   (equal (svex-eval (s14-scratch-read-step-from-base bank w bit a) env)
          (svex-eval (s14-scratch-read-step-from-base bank w bit b) env)))
 :hints (("Goal" :use ((:instance s14-scratch-index-addend-equality (i (if (eql w 4) 0 (mod bit w)))))
   :in-theory (e/d (s14-scratch-read-step-from-base s14-public-limit-term svex-eval svexlist-eval svex-apply)
     (s14-native-scratch-write-index s14-native-scratch-raw-old s14-scratch-read-target-path
      s14-native-scratch-cell-limit m5d-kv-pre-pin s14-native-scratch-row s14-public-register-key
      4vec-concat 4vec-rsh 4vec-part-select 4vec-?* 4vec-plus))
  :do-not-induct t))))

(local (defthmd s14-scratch-physical-bit-limit-eval
 (implies (natp w) (equal (svex-eval (s14-public-limit-term w x) env) (4vec-concat w (svex-eval x env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-physical-bit-rsh-eval
 (implies (natp w) (equal (svex-eval (svex-call 'rsh (list w x)) env) (4vec-rsh w (svex-eval x env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-physical-bit-eval
 (implies (natp i) (equal (svex-eval (s14-scratch-physical-bit-term i x) env)
  (4vec-concat 1 (4vec-rsh i (svex-eval x env)) 0)))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-physical-bit-term svex-rewrite-top-correct
     s14-scratch-physical-bit-limit-eval s14-scratch-physical-bit-rsh-eval (:e natp)) (theory 'minimal-theory))))))

(defun s14-scratch-registered-output-bit (bank w bit physical)
 (4vec-concat 1 (4vec-rsh (if (eql w 4) bit (mod bit w))
        (svex-env-lookup (s14-public-register-key (s14-scratch-read-target-path bank w bit)) physical)) 0))

(local (encapsulate () (local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
 (defthmd s14-scratch-qualified-bit-offset-natp
 (implies (and (natp bit) (posp w)) (natp (if (eql w 4) bit (mod bit w)))) :hints (("Goal" :use ((:instance acl2::mod-type (x bit) (y w)) (:instance acl2::integerp-mod (m bit) (n w))) :in-theory (enable natp posp))))))

(local (defthmd s14-scratch-read-original-real-rise
 (implies (and (bitp rx) (natp bit) (posp w))
   (equal (s14-scratch-registered-output-bit bank w bit (s14-public-native-high prior 1 rx))
          (svex-eval (s14-scratch-read-native-next bank w bit) (s14-public-native-base 1 rx prior))))
 :hints (("Goal" :use (s14-scratch-qualified-bit-offset-natp (:instance s14-public-fitted-register-on-the-real-rising-edge (rst 1) (name (s14-scratch-read-target-path bank w bit)))
   (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (s14-public-register-form (s14-scratch-read-target-path bank w bit))))
   (:instance s14-scratch-physical-bit-eval (i (if (eql w 4) bit (mod bit w)))
       (x (m5d-kv-specialize (s14-public-register-form (s14-scratch-read-target-path bank w bit)))) (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(s14-scratch-registered-output-bit s14-scratch-read-native-next s14-scratch-qualified-bit-offset-natp (:e bitp)) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-every-native-registered-scratch-response-samples-the-labelled-physical-read-port
 (let ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
  (implies (and (bitp rx) (s14-scratch-visible-bitp bank bit))
    (equal (s14-scratch-registered-output-bit bank w bit (s14-public-native-high prior 1 rx))
     (svex-eval (s14-scratch-read-step-from-base bank w bit (s14-scratch-read-labelled-base bank w)) (s14-public-native-base 1 rx prior)))))
 :hints (("Goal" :use (s14-every-registered-visible-scratch-bit-has-the-physical-read-and-hold-cones
   (:instance s14-scratch-read-original-real-rise (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   (:instance s14-every-native-scratch-read-address-is-the-sampled-named-physical-bus (env (s14-public-native-base 1 rx prior)))
   (:instance s14-scratch-read-value-respects-the-address (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
       (a (s14-scratch-read-captured-base bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
       (b (s14-scratch-read-labelled-base bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
       (env (s14-public-native-base 1 rx prior))))
   :in-theory (union-theories '(s14-scratch-visible-bitp s14-scratch-read-route-works
         s14-scratch-read-step-captured-definition s14-scratch-bank-size-positive) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-physical-contactsp (names)
 (if (endp names) t (and (svex-lookup (car names) (cadr (s14-machine-tables)))
                          (s14-scratch-physical-contactsp (cdr names)))))

(defun s14-scratch-public-output-rowsp (rows)
 (if (endp rows) t
  (let* ((r (car rows)) (lane (s14-native-scratch-row (car r))) (pins (nth 6 lane)))
   (and (equal (len pins) (cadddr r)) (s14-scratch-physical-contactsp pins)
        (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))
        (s14-scratch-public-output-rowsp (cdr rows))))))

(assert-event (s14-scratch-public-output-rowsp acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-physical-output-pin-at
 (implies (and (s14-scratch-physical-contactsp pins) (natp i) (< i (len pins)))
          (svex-lookup (nth i pins) (cadr (s14-machine-tables))))
 :hints (("Goal" :induct (nth i pins) :in-theory (e/d (s14-scratch-physical-contactsp nth) (s14-machine-tables svex-lookup))))))

(local (defthmd s14-scratch-physical-output-row-at
 (let* ((r (assoc-eq bank rows)) (lane (s14-native-scratch-row bank)) (pins (nth 6 lane)))
  (implies (and (s14-scratch-public-output-rowsp rows) r)
   (and (equal (len pins) (cadddr r)) (s14-scratch-physical-contactsp pins)
        (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))))) 
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-public-output-rowsp assoc-equal)
 (s14-native-scratch-row s14-scratch-physical-contactsp s14-machine-tables svex-lookup nth))))))

(local (defthmd s14-scratch-read-qualified-public-contacts
 (let* ((lane (s14-native-scratch-row bank)) (pins (nth 6 lane)))
  (implies (s14-scratch-visible-bitp bank bit)
   (and (svex-lookup (nth bit pins) (cadr (s14-machine-tables)))
        (svex-lookup (nth 2 lane) (cadr (s14-machine-tables)))))) 
 :hints (("Goal" :use ((:instance s14-scratch-physical-output-row-at (rows acl2::*s14-scratch-layout*))
 (:instance s14-scratch-physical-output-pin-at (i bit) (pins (nth 6 (s14-native-scratch-row bank)))))
 :in-theory (union-theories '(s14-scratch-visible-bitp (:e s14-scratch-public-output-rowsp)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-contact-delivers-low-snapshot
 (implies (svex-lookup name (cadr (s14-machine-tables)))
  (equal (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior))
         (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
 :hints (("Goal" :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (rst 1))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (m5d-vg-contact name))))
 :in-theory (union-theories '(m5d-kv-pre-pin) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-raw-variable-eval (equal (svex-eval (svex-var var) env) (svex-env-lookup var env)) :hints (("Goal" :in-theory (enable svex-eval)))))

(local (defthmd s14-scratch-read-old-q-native-state
 (implies (and (natp bit) (posp w))
 (equal (svex-eval (s14-scratch-read-prior-q bank w bit) (s14-public-native-base 1 rx prior))
        (s14-scratch-registered-output-bit bank w bit prior)))
 :hints (("Goal" :use (s14-scratch-qualified-bit-offset-natp (:instance m5d-kv-raw-previous-state-is-the-actual-delayed-register (name (s14-scratch-read-target-path bank w bit)))
   (:instance s14-scratch-physical-bit-eval (i (if (eql w 4) bit (mod bit w)))
      (x (svex-var (s14-public-register-key (s14-scratch-read-target-path bank w bit)))) (env (s14-public-native-base 1 rx prior))))
 :in-theory (union-theories '(s14-scratch-read-prior-q s14-scratch-registered-output-bit s14-scratch-qualified-bit-offset-natp
  s14-scratch-raw-variable-eval) (theory 'minimal-theory)) :do-not-induct t))))

(defthmd s14-every-labelled-fitted-scratch-output-is-the-actual-register
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
        (name (nth bit (nth 6 (s14-native-scratch-row bank)))))
  (implies (s14-scratch-visible-bitp bank bit)
   (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
          (s14-scratch-registered-output-bit bank w bit prior))))
 :hints (("Goal" :use (s14-every-registered-visible-scratch-bit-has-the-physical-read-and-hold-cones
  s14-scratch-read-qualified-public-contacts
  (:instance s14-scratch-contact-delivers-low-snapshot (name (nth bit (nth 6 (s14-native-scratch-row bank)))))
  (:instance s14-scratch-read-old-q-native-state (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
 :in-theory (union-theories '(s14-scratch-port-read-q s14-scratch-visible-bitp s14-scratch-bank-size-positive)
    (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-every-registered-scratch-response-appears-on-the-next-actual-named-contact
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))) (high (s14-public-native-high prior 1 rx))
        (name (nth bit (nth 6 (s14-native-scratch-row bank)))))
  (implies (and (bitp rx) (s14-scratch-visible-bitp bank bit))
   (equal (svex-env-lookup name (mv-nth 1 (s14-native-half-clock high 0 1 next-rx nil)))
     (svex-eval (s14-scratch-read-step-from-base bank w bit (s14-scratch-read-labelled-base bank w)) (s14-public-native-base 1 rx prior)))))
 :hints (("Goal" :use ((:instance s14-every-labelled-fitted-scratch-output-is-the-actual-register
                    (prior (s14-public-native-high prior 1 rx)) (rx next-rx))
       s14-every-native-registered-scratch-response-samples-the-labelled-physical-read-port)
 :in-theory (theory 'minimal-theory) :do-not-induct t)))
