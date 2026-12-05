; Relate every fitted W10 read to the trained matrix index and the physical bank at the multiplier.
(in-package "SV")
(include-book "fitted-trained-projection-matrix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-wr-role (pc)
 (case pc (11 :wq) (15 :wk) (19 :wv) (54 :wo) (68 :w1) (72 :w3) (85 :w2) (otherwise :emb)))
(defun ts-wr-geometry (pc) (cdr (assoc-eq (ts-wr-role pc) *s14-table-geometry*)))
(defun ts-wr-flat-form (pc)
 (let* ((shape (ts-wr-geometry pc)) (cols (nth 2 shape)) (rows (nth 1 shape))
        (base (s14-rom-offset (ts-wr-role pc) *s14-table-geometry*))
        (ell (if (equal pc 99) 0 (ts-launch-observe :layer))) (row (ts-gain-row)) (col (ts-launch-observe :column)))
   (s14-public-limit-term 18 (svex-call '+
     (list (svex-call '+ (list base (svex-call '* (list ell (* rows cols)))))
           (svex-call '+ (list (svex-call '* (list row cols)) col)))))))
(defun ts-wr-coordinate-guard (pc)
 (m5d-vg-all (list (ts-head-clock-sized 3 (ts-launch-observe :layer))
     (ts-head-clock-sized (case pc ((15 19) 5) ((68 72) 8) (99 9) (otherwise 6)) (ts-gain-row))
     (ts-head-clock-sized (if (equal pc 85) 8 6) (ts-launch-observe :column)))))
(defun ts-wr-port (pc mode age actual)
 (let* ((address (ts-wr-flat-form pc)) (bank (svex-call 'partsel (list 14 4 address)))
        (guard (m5d-vg-all (list (ts-factor-cursor pc age) (ts-wr-coordinate-guard pc)))))
  (ts-qd-selected guard
    (case mode
      (:address (if actual (ts-head-weight-read-address) (s14-public-limit-term 14 address)))
      (:select (if actual (ts-head-weight-selector t) (if (equal age 0) bank (ts-head-weight-selector nil))))
      (otherwise (if actual (ts-head-weight-port-enables) (if (equal age 0) (svex-call 'lsh (list bank 1)) 0)))))))

(ts-factor-compare (ts-wr-port 11 :address 0 t) (ts-wr-port 11 :address 0 nil) ts-wr-11-address-at-read)
(ts-factor-compare (ts-wr-port 11 :select 0 t) (ts-wr-port 11 :select 0 nil) ts-wr-11-select-at-read)
(ts-factor-compare (ts-wr-port 11 :enable 0 t) (ts-wr-port 11 :enable 0 nil) ts-wr-11-enable-at-read)
(ts-factor-compare (ts-wr-port 15 :address 0 t) (ts-wr-port 15 :address 0 nil) ts-wr-15-address-at-read)
(ts-factor-compare (ts-wr-port 15 :select 0 t) (ts-wr-port 15 :select 0 nil) ts-wr-15-select-at-read)
(ts-factor-compare (ts-wr-port 15 :enable 0 t) (ts-wr-port 15 :enable 0 nil) ts-wr-15-enable-at-read)
(ts-factor-compare (ts-wr-port 19 :address 0 t) (ts-wr-port 19 :address 0 nil) ts-wr-19-address-at-read)
(ts-factor-compare (ts-wr-port 19 :select 0 t) (ts-wr-port 19 :select 0 nil) ts-wr-19-select-at-read)
(ts-factor-compare (ts-wr-port 19 :enable 0 t) (ts-wr-port 19 :enable 0 nil) ts-wr-19-enable-at-read)
(ts-factor-compare (ts-wr-port 54 :address 0 t) (ts-wr-port 54 :address 0 nil) ts-wr-54-address-at-read)
(ts-factor-compare (ts-wr-port 54 :select 0 t) (ts-wr-port 54 :select 0 nil) ts-wr-54-select-at-read)
(ts-factor-compare (ts-wr-port 54 :enable 0 t) (ts-wr-port 54 :enable 0 nil) ts-wr-54-enable-at-read)
(ts-factor-compare (ts-wr-port 68 :address 0 t) (ts-wr-port 68 :address 0 nil) ts-wr-68-address-at-read)
(ts-factor-compare (ts-wr-port 68 :select 0 t) (ts-wr-port 68 :select 0 nil) ts-wr-68-select-at-read)
(ts-factor-compare (ts-wr-port 68 :enable 0 t) (ts-wr-port 68 :enable 0 nil) ts-wr-68-enable-at-read)
(ts-factor-compare (ts-wr-port 72 :address 0 t) (ts-wr-port 72 :address 0 nil) ts-wr-72-address-at-read)
(ts-factor-compare (ts-wr-port 72 :select 0 t) (ts-wr-port 72 :select 0 nil) ts-wr-72-select-at-read)
(ts-factor-compare (ts-wr-port 72 :enable 0 t) (ts-wr-port 72 :enable 0 nil) ts-wr-72-enable-at-read)
(ts-factor-compare (ts-wr-port 85 :address 0 t) (ts-wr-port 85 :address 0 nil) ts-wr-85-address-at-read)
(ts-factor-compare (ts-wr-port 85 :select 0 t) (ts-wr-port 85 :select 0 nil) ts-wr-85-select-at-read)
(ts-factor-compare (ts-wr-port 85 :enable 0 t) (ts-wr-port 85 :enable 0 nil) ts-wr-85-enable-at-read)
(ts-factor-compare (ts-wr-port 99 :address 0 t) (ts-wr-port 99 :address 0 nil) ts-wr-99-address-at-read)
(ts-factor-compare (ts-wr-port 99 :select 0 t) (ts-wr-port 99 :select 0 nil) ts-wr-99-select-at-read)
(ts-factor-compare (ts-wr-port 99 :enable 0 t) (ts-wr-port 99 :enable 0 nil) ts-wr-99-enable-at-read)

(defun ts-wr-hold-port (select actual)
   (ts-qd-selected (ts-gm-clock *ts-mw-sites* 1)
     (if select (ts-head-weight-selector actual) (if actual (ts-head-weight-port-enables) 0))))
(ts-factor-compare (ts-wr-hold-port t t) (ts-wr-hold-port t nil) ts-wr-all-eight-hold-the-bank)
(ts-factor-compare (ts-wr-hold-port nil t) (ts-wr-hold-port nil nil) ts-wr-all-eight-disable-rom-at-hold)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 0) (ts-head-weight-selected-bank-word 0) ts-wr-bank-0-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 1) (ts-head-weight-selected-bank-word 1) ts-wr-bank-1-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 2) (ts-head-weight-selected-bank-word 2) ts-wr-bank-2-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 3) (ts-head-weight-selected-bank-word 3) ts-wr-bank-3-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 4) (ts-head-weight-selected-bank-word 4) ts-wr-bank-4-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 5) (ts-head-weight-selected-bank-word 5) ts-wr-bank-5-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 6) (ts-head-weight-selected-bank-word 6) ts-wr-bank-6-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 7) (ts-head-weight-selected-bank-word 7) ts-wr-bank-7-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 8) (ts-head-weight-selected-bank-word 8) ts-wr-bank-8-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 9) (ts-head-weight-selected-bank-word 9) ts-wr-bank-9-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 10) (ts-head-weight-selected-bank-word 10) ts-wr-bank-10-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 11) (ts-head-weight-selected-bank-word 11) ts-wr-bank-11-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 12) (ts-head-weight-selected-bank-word 12) ts-wr-bank-12-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 13) (ts-head-weight-selected-bank-word 13) ts-wr-bank-13-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 14) (ts-head-weight-selected-bank-word 14) ts-wr-bank-14-drives-the-actual-weight)
(ts-factor-compare (ts-head-weight-selected-multiplier-word 15) (ts-head-weight-selected-bank-word 15) ts-wr-bank-15-drives-the-actual-weight)

(defun ts-wr-coordinates-p (pc env)
 (and (unsigned-byte-p 3 (svex-eval (ts-launch-observe :layer) env))
      (unsigned-byte-p (case pc ((15 19) 5) ((68 72) 8) (99 9) (otherwise 6)) (svex-eval (ts-gain-row) env))
      (unsigned-byte-p (if (equal pc 85) 8 6) (svex-eval (ts-launch-observe :column) env))))
(local (defthmd ts-wr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-wr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-wr-read-guard-is-live
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 0 env) (ts-wr-coordinates-p pc env))
    (equal (svex-eval (m5d-vg-all (list (ts-factor-cursor pc 0) (ts-wr-coordinate-guard pc))) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-wr-coordinates-p ts-wr-coordinate-guard
     ts-factor-cursor ts-factor-clock-p ts-wr-known-equality ts-wr-eval-bitand ts-product-clock-defined-size-makes-the-test-true
     m5d-vg-all ts-row-eval-of-integer member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp)
     (:e natp) (:e integerp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wr-all-read-equations
 (implies (and (member-equal pc *ts-mw-sites*) (member-equal mode '(:address :select :enable)))
  (equal (svex-eval (ts-wr-port pc mode 0 t) env) (svex-eval (ts-wr-port pc mode 0 nil) env)))
 :hints (("Goal" :use (ts-wr-11-address-at-read ts-wr-11-select-at-read ts-wr-11-enable-at-read
    ts-wr-15-address-at-read ts-wr-15-select-at-read ts-wr-15-enable-at-read
    ts-wr-19-address-at-read ts-wr-19-select-at-read ts-wr-19-enable-at-read
    ts-wr-54-address-at-read ts-wr-54-select-at-read ts-wr-54-enable-at-read
    ts-wr-68-address-at-read ts-wr-68-select-at-read ts-wr-68-enable-at-read
    ts-wr-72-address-at-read ts-wr-72-select-at-read ts-wr-72-enable-at-read
    ts-wr-85-address-at-read ts-wr-85-select-at-read ts-wr-85-enable-at-read
    ts-wr-99-address-at-read ts-wr-99-select-at-read ts-wr-99-enable-at-read)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defun ts-wr-read-reference (pc mode)
 (let* ((address (ts-wr-flat-form pc)) (bank (svex-call 'partsel (list 14 4 address))))
  (case mode (:address (s14-public-limit-term 14 address)) (:select bank) (otherwise (svex-call 'lsh (list bank 1))))))
(defun ts-wr-observe (mode)
 (case mode (:address (ts-head-weight-read-address)) (:select (ts-head-weight-selector t)) (otherwise (ts-head-weight-port-enables))))
(defthmd ts-wr-the-eight-weighted-instructions-read-the-address-and-bank-of-the-fitted-coordinate
 (implies (and (member-equal pc *ts-mw-sites*) (member-equal mode '(:address :select :enable))
           (ts-factor-clock-p pc 0 env) (ts-wr-coordinates-p pc env))
    (equal (svex-eval (ts-wr-observe mode) env) (svex-eval (ts-wr-read-reference pc mode) env)))
 :hints (("Goal" :use (ts-wr-read-guard-is-live ts-wr-all-read-equations
   (:instance ts-probability-true-guard-selects-the-expression
     (en (m5d-vg-all (list (ts-factor-cursor pc 0) (ts-wr-coordinate-guard pc)))) (rhs (ts-wr-observe mode)))
   (:instance ts-probability-true-guard-selects-the-expression
     (en (m5d-vg-all (list (ts-factor-cursor pc 0) (ts-wr-coordinate-guard pc)))) (rhs (ts-wr-read-reference pc mode))))
   :in-theory (union-theories '(ts-wr-port ts-wr-read-reference ts-wr-observe ts-qd-selected (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-wr-numeric-add-and-multiply
  (implies (and (integerp (svex-eval lhs env)) (integerp (svex-eval rhs env)))
           (and (equal (svex-eval (svex-call '+ (list lhs rhs)) env)
                       (+ (svex-eval lhs env) (svex-eval rhs env)))
                (equal (svex-eval (svex-call '* (list lhs rhs)) env)
                       (* (svex-eval lhs env) (svex-eval rhs env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-plus 4vec-times 4vec-p-when-integerp)))))

(local (defthmd ts-wr-numeric-slice
  (implies (and (natp start) (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'partsel (list start width form)) env)
                  (loghead width (logtail start (svex-eval form env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))

(local (defthmd ts-wr-numeric-lsh
 (implies (and (natp (svex-eval sh env)) (integerp (svex-eval val env)))
   (equal (svex-eval (svex-call 'lsh (list sh val)) env) (ash (svex-eval val env) (svex-eval sh env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-lsh 4vec-shift-core)))))
(defun ts-wr-model-address (pc env)
 (s14-flat-address (list :rom (ts-wr-role pc)
   (if (equal pc 99) 0 (svex-eval (ts-launch-observe :layer) env))
   (svex-eval (ts-gain-row) env) (svex-eval (ts-launch-observe :column) env))))
(local (defthmd ts-wr-normalize-offset
 (implies (and (integerp layer) (integerp rows) (integerp cols) (integerp row))
   (equal (* (+ (* layer rows) row) cols) (+ (* layer (* rows cols)) (* row cols))))
 :hints (("Goal" :nonlinearp t))))
(local (defthmd ts-wr-normalize-reordered-offset
 (implies (and (integerp layer) (integerp rows) (integerp cols) (integerp row))
   (equal (* (+ row (* layer rows)) cols) (+ (* layer (* rows cols)) (* row cols))))
 :hints (("Goal" :nonlinearp t))))
(local (defthmd ts-wr-flat-form-evaluates-to-the-executable-rom-index
 (implies (and (member-equal pc *ts-mw-sites*) (ts-wr-coordinates-p pc env))
   (and (integerp (ts-wr-model-address pc env))
        (equal (svex-eval (ts-wr-flat-form pc) env) (loghead 18 (ts-wr-model-address pc env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-wr-model-address ts-wr-flat-form ts-wr-geometry ts-wr-coordinates-p
        s14-flat-address ts-wr-role member-equal car-cons cdr-cons ts-rng-width-on-an-integer ts-row-eval-of-integer
        ts-wr-numeric-add-and-multiply acl2::commutativity-of-+ acl2::associativity-of-+ acl2::commutativity-2-of-+
        ts-wr-normalize-offset ts-wr-normalize-reordered-offset
        (:forward-chaining acl2::unsigned-byte-p-forward) acl2::unicity-of-0 acl2::unicity-of-1 acl2::functional-self-inversion-of-minus
        (:e s14-rom-offset) (:e ts-wr-role) (:e assoc-equal) (:e nth) (:e car) (:e cdr) (:e consp)
        (:e endp) (:e natp) (:e integerp) (:e binary-+) (:e binary-*) (:e equal) nth acl2::ifix-when-integerp fix
        (:e zp) (:e unary--)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-wr-splitting-low-eighteen-gives-the-model-bits
 (implies (integerp index)
  (and (equal (loghead 14 (loghead 18 index)) (loghead 14 index))
       (equal (loghead 4 (logtail 14 (loghead 18 index))) (loghead 4 (logtail 14 index))))) :rule-classes nil))
(local (defthmd ts-wr-bank-is-natural
 (natp (loghead 4 x))))
(local (defthmd ts-wr-one-hot-image
 (let* ((index (ts-wr-model-address pc env)) (bank (loghead 4 (logtail 14 index))))
 (implies (and (member-equal pc *ts-mw-sites*) (ts-wr-coordinates-p pc env))
    (equal (svex-eval (ts-wr-read-reference pc :enable) env) (ash 1 bank))))
 :hints (("Goal" :use (ts-wr-flat-form-evaluates-to-the-executable-rom-index
     (:instance ts-wr-splitting-low-eighteen-gives-the-model-bits (index (ts-wr-model-address pc env))))
  :in-theory (union-theories '(ts-wr-read-reference ts-wr-numeric-slice ts-wr-numeric-lsh ts-wr-bank-is-natural
    ts-row-eval-of-integer acl2::loghead-type (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wr-every-projection-reads-the-low-address-and-one-hot-bank-of-its-reference-coefficient
 (let* ((index (ts-wr-model-address pc env)) (bank (loghead 4 (logtail 14 index))))
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 0 env) (ts-wr-coordinates-p pc env))
   (and (equal (svex-eval (ts-head-weight-read-address) env) (loghead 14 index))
        (equal (svex-eval (ts-head-weight-selector t) env) bank)
        (equal (svex-eval (ts-head-weight-port-enables) env) (ash 1 bank)))))
 :hints (("Goal" :use (ts-wr-one-hot-image ts-wr-flat-form-evaluates-to-the-executable-rom-index
      (:instance ts-wr-the-eight-weighted-instructions-read-the-address-and-bank-of-the-fitted-coordinate (mode :address))
      (:instance ts-wr-the-eight-weighted-instructions-read-the-address-and-bank-of-the-fitted-coordinate (mode :select))
      (:instance ts-wr-the-eight-weighted-instructions-read-the-address-and-bank-of-the-fitted-coordinate (mode :enable))
      (:instance ts-wr-splitting-low-eighteen-gives-the-model-bits (index (ts-wr-model-address pc env))))
   :in-theory (union-theories '(ts-wr-observe ts-wr-read-reference ts-wr-numeric-slice ts-wr-numeric-lsh ts-rng-width-on-an-integer
          ts-row-eval-of-integer acl2::loghead-type (:e member-equal) (:e natp) (:e equal) (:e integerp))
            (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-wr-actual-mux-agrees-for-all-sixteen-banks
 (implies (member-equal bank '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
   (equal (svex-eval (ts-head-weight-selected-multiplier-word bank) env)
          (svex-eval (ts-head-weight-selected-bank-word bank) env)))
 :hints (("Goal" :use (ts-wr-bank-0-drives-the-actual-weight ts-wr-bank-1-drives-the-actual-weight ts-wr-bank-2-drives-the-actual-weight ts-wr-bank-3-drives-the-actual-weight ts-wr-bank-4-drives-the-actual-weight ts-wr-bank-5-drives-the-actual-weight ts-wr-bank-6-drives-the-actual-weight ts-wr-bank-7-drives-the-actual-weight ts-wr-bank-8-drives-the-actual-weight ts-wr-bank-9-drives-the-actual-weight ts-wr-bank-10-drives-the-actual-weight ts-wr-bank-11-drives-the-actual-weight ts-wr-bank-12-drives-the-actual-weight ts-wr-bank-13-drives-the-actual-weight ts-wr-bank-14-drives-the-actual-weight ts-wr-bank-15-drives-the-actual-weight)
    :in-theory (union-theories '(member-equal car-cons cdr-cons (:e equal) (:e consp) (:e car) (:e cdr) (:e endp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wr-any-of-the-sixteen-selected-rom-banks-supplies-the-actual-multiplier-weight
 (implies (and (member-equal bank '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
             (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word bank) env))
             (equal (svex-eval (ts-head-weight-selector nil) env) bank))
   (equal (svex-eval (ts-head-arithmetic-field :weight) env) (svex-eval (ts-head-weight-bank-word bank) env)))
 :hints (("Goal" :use (ts-wr-actual-mux-agrees-for-all-sixteen-banks
         (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard (width 10) (form (ts-head-weight-bank-word bank))))
   :in-theory (union-theories '(ts-head-weight-selected-multiplier-word ts-head-weight-selected-bank-word ts-head-weight-when-selected
                      ts-head-clock-sized ts-head-clock-eval-boolean-and ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                      member-equal (:e member-equal) (:e integerp) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-wr-the-clock-after-each-weight-read-holds-the-bank-selector-and-disables-all-rom-reads
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 1 env))
   (and (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env))
        (equal (svex-eval (ts-head-weight-port-enables) env) 0)))
 :hints (("Goal" :use (ts-wr-all-eight-hold-the-bank ts-wr-all-eight-disable-rom-at-hold
      (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs *ts-mw-sites*) (age 1))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-clock *ts-mw-sites* 1)) (rhs (ts-head-weight-selector t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-clock *ts-mw-sites* 1)) (rhs (ts-head-weight-selector nil)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-clock *ts-mw-sites* 1)) (rhs (ts-head-weight-port-enables)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-gm-clock *ts-mw-sites* 1)) (rhs 0)))
    :in-theory (union-theories '(ts-wr-hold-port ts-qd-selected ts-row-eval-of-integer (:e integer-listp) (:e integerp) (:e natp) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
