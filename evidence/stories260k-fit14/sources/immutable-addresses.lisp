(in-package "SV")
(include-book "fixed-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
; The same ADD-mode numeric truth tables used by this 206-gate cone are proved
; against the literal vendor HDL by m5d-fitted-address-adder-table.
(include-book "kv-plane" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconsts (*s14-stride-design* state)
 (b* (((mv (vl::vl-loadresult src) state)
        (vl::vl-load (vl::make-vl-loadconfig :start-files '("stride-wrap.sv" "stride-vendor.sv")
                        :include-dirs '(".") :search-path '(".") :defines (vl::vl-make-initial-defines '("SYNTHESIS")))))
      ((mv err result & &) (vl::vl-design->sv-design "s14_stride" src.design (vl::make-vl-simpconfig))))
     (and err (er hard? 's14-stride-design "Cannot import fitted DSP mode: ~@0" err))
     (mv result state)))
(defconst *s14-stride-lane*
 (let* ((mods (design->modalist *s14-stride-design*))
        (top (cdr (assoc-equal "s14_stride" mods)))
        (instance (cdr (assoc-equal "unit" (module->insts top)))))
    (cdr (assoc-equal instance mods))))
(defun s14-stride-settle (fields env)
 (if (endp fields) env
    (let ((rhs (s14-module-driver (caar fields) (cadar fields) *s14-stride-lane*)))
      (s14-stride-settle (cdr fields) (acons (caar fields)
                 (with-fast-alist env (svex-rewrite-top (svex-compose rhs env))) env)))))
(defconst *s14-stride-actual*
 (cdr (assoc-equal "DOUT" (s14-stride-settle
      '(("ina" 12) ("inb" 12) ("a0" 24) ("b0" 24) ("mult_out0" 24) ("out0" 24) ("d_out" 24) ("DOUT" 24))
      (list (cons "A" (svex-call 'partsel '(0 9 "i"))) (cons "B" 172))))))
(assert-event (equal (svex-vars *s14-stride-actual*) '("i")))
(defun s14-stride-value (i) (svex-eval *s14-stride-actual* (list (cons "i" i))))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s14-native-weight-stride-is-172
 (implies (unsigned-byte-p 9 i) (equal (s14-stride-value i) (* 172 i))) :rule-classes nil)
(include-book "addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "immutable-address-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(defun s14-native-rom-address-table ()
 (let* ((env (s14-native-compile acl2::*s14-rom-address-gates*
              (s14-model-native-cuts acl2::*s14-rom-address-cuts* nil)))
        (bits (s14-native-lookup acl2::*s14-rom-address-outputs* env))
        (out (list (s14-native-pack-bits (take 18 bits)) (s14-native-pack-bits (nthcdr 18 bits)))))
   (prog2$ (fast-alist-free env) out)))
(defconst *s14-native-rom-address-table* (s14-native-rom-address-table))
(defun s14-native-rom-address-row (pc)
 (let ((env (list (cons "pc" pc) (cons "product" *s14-stride-actual*))))
   (with-fast-alist env (svexlist-rewrite-top (svexlist-compose *s14-native-rom-address-table* env)))))
(defun s14-native-rom-addresses (n)
 (if (zp n) nil
   (cons (s14-native-rom-address-row (1- n)) (s14-native-rom-addresses (1- n)))))
(defconst *s14-native-rom-addr-rows* (reverse (s14-native-rom-addresses 104)))
(defun s14-logical-rom-uses (args index w r)
 (if (endp args) t
  (let ((bank (s14-read-bank (car args))))
    (and (case bank
           (:weights (equal w (s14-flat-address (acl2::tp-address (car args) index))))
           (:rotary (equal r (* 16 (s14-flat-address (acl2::tp-address (car args) index)))))
           (otherwise t))
         (s14-logical-rom-uses (cdr args) index w r)))))
(defun s14-native-rom-address-refines (pc i j k ell pos token)
 (let* ((env (list (cons "i" i) (cons "j" j) (cons "ell" ell) (cons "pos" pos) (cons "token" token)))
        (pair (with-fast-alist env (svexlist-eval (nth pc *s14-native-rom-addr-rows*) env)))
        (insn (nth pc *s14-pc-insns*))
        (index (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
    (and (s14-logical-rom-uses (cddr insn) index (car pair) (cadr pair))
         (implies (eq (car insn) :embed)
                  (equal (car pair) (s14-flat-address (list :rom :emb 0 token i)))))))
(defun s14-native-rom-address-obligations (n)
 (if (zp n) nil
    (let* ((pc (1- n)) (name (acl2::packn-pos (list 's14-fitted-rom-address-pc- pc) 's14-native-rom-addresses)))
      (cons `(fgl::def-fgl-thm ,name
               (implies (s14-in-address-domain ,pc i j k ell pos token arg0)
                        (s14-native-rom-address-refines ,pc i j k ell pos token)) :rule-classes nil)
            (s14-native-rom-address-obligations pc)))))
(make-event (cons 'progn (reverse (s14-native-rom-address-obligations 104))))
