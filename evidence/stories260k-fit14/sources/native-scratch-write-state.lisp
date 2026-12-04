; Inspect each actual fit14 write state equation. Relate its private address
; and data signals to the independently named pre-edge hardware pins using
; checked four-valued miters, then bind the full state update to the real edge.
(in-package "SV")

(include-book "routed-kv-state-forms" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "event-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(include-book "scratch-layout-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(include-book "snapshot-check" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (value-triple (acl2::tshell-ensure)))

(defun s14-native-scratch-path (bank cell reg)
 (let ((base (str::downcase-string (symbol-name bank))))
  (cons "core" (cons (concatenate 'string base "_mem_" base "_mem_0_" (str::natstr cell) "_s") reg))))

(defun s14-native-scratch-form (bank cell reg)
 (m5d-kv-specialize (s14-public-register-form (s14-native-scratch-path bank cell reg))))

(defun s14-native-scratch-row (bank) (assoc-eq bank acl2::*s14-native-event-lanes*))

(defun s14-native-scratch-direct-data (bank n)
 (let ((name (nth n (nth 7 (s14-native-scratch-row bank)))))
   (if (stringp name) (m5d-kv-pre-pin name) 0)))

(defun s14-native-scratch-we (bank) (m5d-kv-pre-pin (nth 3 (s14-native-scratch-row bank))))

(defun s14-native-scratch-write-parts (n x)
 (if (or (zp n) (not (eq (car x) 'partinst))) nil
   (cons (list (cadr x) (caddr x) (nth 4 x))
         (s14-native-scratch-write-parts (1- n) (cadddr x)))))

(defun s14-native-scratch-offset (term)
 (let ((a (if (and (eq (car term) 'concat) (equal (cadr term) 32)) (caddr term) term)))
    (if (eq (car a) '+) (caddr a) 0)))

(defun s14-native-scratch-base (term)
 (let ((a (if (and (eq (car term) 'concat) (equal (cadr term) 32)) (caddr term) term)))
    (if (eq (car a) '+) (cadr a) a)))

(defun s14-native-scratch-sdp-addr-term (base i)
 (svex-rewrite-top (s14-public-limit-term 32 (svex-call '+ (list base i)))))

(defun s14-native-scratch-base-ref (bank width)
 (let* ((r (s14-native-scratch-form bank 0 (if (equal width 4) "mem0" "ram_MEM")))
        (a (cadr (caddr (caddr r)))))
   (if (equal width 4) a (s14-native-scratch-base a))))

(defun s14-native-scratch-cell-reg (width plane)
 (if (equal width 4) (concatenate 'string "mem" (str::natstr plane)) "ram_MEM"))

(defun s14-native-scratch-cell-limit (width) (if (eql width 4) 16 16384))

(defun s14-native-scratch-raw-old (bank cell width plane)
 (svex-var (s14-public-register-key (s14-native-scratch-path bank cell (s14-native-scratch-cell-reg width plane)))))

(defun s14-native-scratch-write-index (base i)
 (if (zp i) base (s14-native-scratch-sdp-addr-term base i)))

(defun s14-native-scratch-labelled-base (bank width)
 (let* ((row (s14-native-scratch-row bank)) (aw (len (nth 5 row)))
        (s (str::downcase-string (symbol-name bank)))
        (wa (svex-rewrite-top (m5d-kv-pre-word (concatenate 'string s "_wa") aw)))
        (shift (case width (16 4) (32 5) (otherwise 0))))
    (if (equal shift 0) wa (svex-rewrite-top (svex-call 'concat (list shift 0 wa))))))

(defun s14-native-scratch-part-find (off parts)
 (if (endp parts) nil (if (eql (s14-native-scratch-offset (caar parts)) off) (car parts)
                         (s14-native-scratch-part-find off (cdr parts)))))

(defun s14-native-scratch-leaf-difference (a b)
 (svex-rewrite-top (s14-public-limit-term 1 (svex-call 'bitnot (list (svex-call '=== (list a b)))))))

(defun s14-native-scratch-ordered-di (bank cell width plane n fullp)
 (if (zp n) nil
  (let* ((off (- width n)) (reg (s14-native-scratch-cell-reg width plane))
        (f (s14-native-scratch-form bank cell reg)) (u (caddr (caddr f)))
        (ps (s14-native-scratch-write-parts width u))
        (real (if (eql width 4) (nth 4 u) (caddr (s14-native-scratch-part-find off ps))))
        (di (if fullp real (s14-native-scratch-direct-data bank (+ (* width cell) (if (eql width 4) plane off))))))
     (if (eql width 4) (list di)
         (cons di (s14-native-scratch-ordered-di bank cell width plane (1- n) fullp))))))

(defun s14-native-scratch-pack (terms)
 (if (endp terms) 0 (svex-call 'concat (list 1 (car terms) (s14-native-scratch-pack (cdr terms))))))

(defun s14-native-scratch-row-data (bank width count fullp)
 (if (zp count) nil
   (let ((c (1- count)))
    (append (if (eql width 4)
      (list (car (s14-native-scratch-ordered-di bank c 4 0 4 fullp)) (car (s14-native-scratch-ordered-di bank c 4 1 4 fullp))
            (car (s14-native-scratch-ordered-di bank c 4 2 4 fullp)) (car (s14-native-scratch-ordered-di bank c 4 3 4 fullp)))
        (s14-native-scratch-ordered-di bank c width 0 width fullp))
     (s14-native-scratch-row-data bank width c fullp)))))

(defun s14-native-scratch-miter-data (bank width count)
 (s14-native-scratch-leaf-difference (s14-native-scratch-pack (s14-native-scratch-row-data bank width count t))
       (s14-native-scratch-pack (s14-native-scratch-row-data bank width count nil))))

(defun s14-native-scratch-miter-addr (bank width)
 (s14-native-scratch-leaf-difference (s14-native-scratch-base-ref bank width) (s14-native-scratch-labelled-base bank width)))

(local (defthm s14-scratch-routing-empty-mask (svex-env-boolmasks-ok env nil)
 :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local (defthmd s14-native-scratch-leaf-difference-meaning
 (equal (svex-eval (s14-native-scratch-leaf-difference a b) env)
        (if (equal (svex-eval a env) (svex-eval b env)) 0 1))
 :hints (("Goal" :in-theory (enable s14-native-scratch-leaf-difference s14-public-limit-term
      svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-bitnot 4vec-concat bool->vec)))))

(defun s14-scratch-route-agrees (bank width count env)
 (and (equal (svex-eval (s14-native-scratch-base-ref bank width) env)
             (svex-eval (s14-native-scratch-labelled-base bank width) env))
      (equal (svex-eval (s14-native-scratch-pack (s14-native-scratch-row-data bank width count t)) env)
             (svex-eval (s14-native-scratch-pack (s14-native-scratch-row-data bank width count nil)) env))))

(local (defthmd s14-scratch-circuit-certificate-entails-route
 (implies (and (s14-snapshot-verified-proof (s14-native-scratch-miter-addr bank width) nil addr-proof)
               (s14-snapshot-verified-proof (s14-native-scratch-miter-data bank width count) nil data-proof))
        (s14-scratch-route-agrees bank width count env))
 :hints (("Goal" :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
               (term (s14-native-scratch-miter-addr bank width)) (proof addr-proof) (bools nil))
        (:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
               (term (s14-native-scratch-miter-data bank width count)) (proof data-proof) (bools nil)))
      :in-theory (union-theories '(s14-native-scratch-miter-addr s14-native-scratch-miter-data
        s14-scratch-route-agrees s14-native-scratch-leaf-difference-meaning s14-scratch-routing-empty-mask
        (:e svar-boolmasks-p) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-write-proof (m)
 (declare (xargs :mode :program))
 (b* (((mv err aig) (s14-snapshot-miter-aig m nil))
      ((when err) (er hard? 's14-scratch-write-proof "Scratch full-board miter shape: ~x0" err))
      ((unless aig) nil))
   (s14-snapshot-collect-lrat (s14-snapshot-aig-clauses aig))))

(defun s14-scratch-write-prove-ports (rows)
 (declare (xargs :mode :program))
 (if (endp rows) nil
   (let* ((r (car rows)) (k (car r)) (count (cadr r)) (w (caddr r))
        (pa (s14-scratch-write-proof (s14-native-scratch-miter-addr k w)))
        (pd (s14-scratch-write-proof (s14-native-scratch-miter-data k w count)))
        (name (acl2::packn-pos (list 's14-native-scratch-routed- k) 's14-scratch-write-proof)))
    (cons `(local (defthm ,name (s14-scratch-route-agrees ,k ,w ,count env)
      :hints (("Goal" :use ((:instance s14-scratch-circuit-certificate-entails-route
          (bank ,k) (width ,w) (count ,count) (addr-proof ',pa) (data-proof ',pd)))
         :in-theory (union-theories '((:e s14-native-scratch-miter-addr)
           (:e s14-native-scratch-miter-data) (:e s14-snapshot-verified-proof)) (theory 'minimal-theory))))))
     (s14-scratch-write-prove-ports (cdr rows))))))

(make-event (value (cons 'progn (s14-scratch-write-prove-ports acl2::*s14-scratch-layout*))))

(defthmd s14-all-fourteen-scratch-writes-derive-address-and-data-from-physical-pins
 (let ((r (assoc-eq k acl2::*s14-scratch-layout*)))
  (implies r (s14-scratch-route-agrees k (caddr r) (cadr r) env)))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e equal)
    s14-native-scratch-routed-x s14-native-scratch-routed-n s14-native-scratch-routed-q s14-native-scratch-routed-k
    s14-native-scratch-routed-v s14-native-scratch-routed-out s14-native-scratch-routed-score s14-native-scratch-routed-prob
    s14-native-scratch-routed-max s14-native-scratch-routed-sum s14-native-scratch-routed-att s14-native-scratch-routed-gate
    s14-native-scratch-routed-up s14-native-scratch-routed-logit) (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-apply-byte-lanes (n width base bits old)
 (if (zp n) old
  (let ((off (logxor (- width n) (- width 8))))
   (svex-call 'partinst (list (s14-native-scratch-write-index base off) 1
        (s14-scratch-apply-byte-lanes (1- n) width base bits old) (nth off bits))))))

(defun s14-scratch-lane-write-form (bank cell width plane)
 (let* ((old (s14-native-scratch-raw-old bank cell width plane))
        (ce (s14-native-scratch-we bank)) (base (s14-native-scratch-base-ref bank width))
        (signals (s14-native-scratch-ordered-di bank cell width plane width t))
        (written (if (eql width 4) (svex-call 'partinst (list base 1 old (car signals)))
          (s14-scratch-apply-byte-lanes width width base signals old))))
   (s14-public-limit-term (s14-native-scratch-cell-limit width) (svex-call '?* (list ce written old)))))

(defun s14-scratch-lane-checked-registers (bank cell width n)
 (if (zp n) t
   (and (hons-equal (s14-native-scratch-form bank cell (s14-native-scratch-cell-reg width (1- n)))
                     (s14-scratch-lane-write-form bank cell width (1- n)))
        (s14-scratch-lane-checked-registers bank cell width (1- n)))))

(defun s14-scratch-lane-checked-macros (bank n width)
 (if (zp n) t (and (s14-scratch-lane-checked-registers bank (1- n) width (if (eql width 4) 4 1))
                   (s14-scratch-lane-checked-macros bank (1- n) width))))

(defun s14-scratch-lane-checked-layout (rows)
 (if (endp rows) t (and (s14-scratch-lane-checked-macros (caar rows) (cadar rows) (caddar rows))
                        (s14-scratch-lane-checked-layout (cdr rows)))))

(assert-event (s14-scratch-lane-checked-layout acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-checked-plane-at
 (implies (and (s14-scratch-lane-checked-registers bank cell w n) (natp plane) (natp n) (< plane n))
  (equal (s14-native-scratch-form bank cell (s14-native-scratch-cell-reg w plane)) (s14-scratch-lane-write-form bank cell w plane)))
 :hints (("Goal" :induct (s14-scratch-lane-checked-registers bank cell w n)
   :in-theory (e/d (s14-scratch-lane-checked-registers) (s14-native-scratch-form s14-scratch-lane-write-form s14-native-scratch-cell-reg))))))

(local (defthmd s14-scratch-checked-macro-at
 (implies (and (s14-scratch-lane-checked-macros bank n w) (natp cell) (natp n) (< cell n))
     (s14-scratch-lane-checked-registers bank cell w (if (eql w 4) 4 1)))
 :hints (("Goal" :induct (s14-scratch-lane-checked-macros bank n w)
    :in-theory (e/d (s14-scratch-lane-checked-macros) (s14-scratch-lane-checked-registers))))))

(local (defthmd s14-scratch-checked-layout-at
 (let ((r (assoc-eq bank rows)))
  (implies (and (s14-scratch-lane-checked-layout rows) r)
      (s14-scratch-lane-checked-macros bank (cadr r) (caddr r))))
 :hints (("Goal" :induct (len rows)
  :in-theory (e/d (s14-scratch-lane-checked-layout assoc-equal) (s14-scratch-lane-checked-macros))))))

(defun s14-scratch-layout-cell-ok (bank cell plane)
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*)))
  (and r (natp cell) (natp plane) (< cell (cadr r)) (< plane (if (eql (caddr r) 4) 4 1)))))

(local (defthm s14-scratch-counts-positive
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*)))
  (implies r (natp (cadr r))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e natp))
                               (theory 'minimal-theory))))))

(defthmd s14-compiled-write-cone-agrees-with-every-named-scratch-part
 (let ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   (implies (s14-scratch-layout-cell-ok bank cell plane)
       (equal (s14-native-scratch-form bank cell (s14-native-scratch-cell-reg w plane))
              (s14-scratch-lane-write-form bank cell w plane))))
 :hints (("Goal" :use ((:instance s14-scratch-checked-layout-at (rows acl2::*s14-scratch-layout*))
    (:instance s14-scratch-checked-macro-at (n (cadr (assoc-eq bank acl2::*s14-scratch-layout*)))
                     (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
    (:instance s14-scratch-checked-plane-at (n (if (eql (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) 4) 4 1))
                     (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
   :in-theory (union-theories '(s14-scratch-layout-cell-ok s14-scratch-counts-positive
              (:e natp) (:e equal) (:e s14-scratch-lane-checked-layout)) (theory 'minimal-theory)) :do-not-induct t)))

(defthmd s14-all-physical-scratch-writes-are-computed-from-original-native-ram
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
        (key (s14-public-register-key (s14-native-scratch-path bank cell (s14-native-scratch-cell-reg w plane)))))
   (implies (and (bitp rx) (s14-scratch-layout-cell-ok bank cell plane))
     (equal (svex-env-lookup key (s14-public-native-high prior 1 rx))
       (svex-eval (s14-scratch-lane-write-form bank cell w plane) (s14-public-native-base 1 rx prior)))))
 :hints (("Goal" :use (s14-compiled-write-cone-agrees-with-every-named-scratch-part
   (:instance s14-public-fitted-register-on-the-real-rising-edge (rst 1)
    (name (s14-native-scratch-path bank cell (s14-native-scratch-cell-reg (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane))))
   (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
    (term (s14-public-register-form (s14-native-scratch-path bank cell
       (s14-native-scratch-cell-reg (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) plane))))))
   :in-theory (union-theories '(s14-native-scratch-form (:e bitp)) (theory 'minimal-theory)) :do-not-induct t)))
