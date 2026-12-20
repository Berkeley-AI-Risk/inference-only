(in-package "SV")

(include-book "g50-reset-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

; These are the two input expressions in the elaborated product circuit.
; Prove their signed interpretation separately from the multiplier.
(defun fq468-projection-native-product-weight (weight)
  (let ((sign (4vec-rsh 9 weight)))
    (4vec-sign-ext 27 (4vec-concat 10 weight (4vec-concat 16 (4vec-sign-ext 1 sign) sign)))))

(defun fq468-projection-native-product-activation (activation)
  (4vec-sign-ext 18 (4vec-concat 16 activation (4vec-sign-ext 1 (4vec-rsh 15 activation)))))

(defun fq468-projection-native-product-word (activation weight)
  (4vec-concat 26 (4vec-times (fq468-projection-native-product-weight weight)
                             (fq468-projection-native-product-activation activation))
               0))

(local (defmacro fq468-check-projection-product-sign-extension (input check lemma theorem width bound)
  `(progn
     (defun ,check (n)
       (if (zp n) t
         (and (equal (,input (1- n)) (logext ,width (1- n)))
              (,check (1- n)))))
     (defthm ,lemma
       (implies (and (natp n) (natp x) (< x n) (,check n))
                (equal (,input x) (logext ,width x)))
       :hints (("Goal" :induct (,check n) :in-theory (disable ,input logext)))
       :rule-classes nil)
     (assert-event (,check ,bound))
     (defthm ,theorem
       (implies (unsigned-byte-p ,width x)
                (equal (,input x) (logext ,width x)))
       :hints (("Goal" :use ((:instance ,lemma (n ,bound)))
                :in-theory (e/d (unsigned-byte-p integer-range-p) (,input logext))))))))

(local (fq468-check-projection-product-sign-extension
        fq468-projection-native-product-weight
        fq468-projection-check-product-weight fq468-projection-checked-product-weight
        fq468-projection-native-product-weight-is-signed 10 1024))

(local (fq468-check-projection-product-sign-extension
        fq468-projection-native-product-activation
        fq468-projection-check-product-activation fq468-projection-checked-product-activation
        fq468-projection-native-product-activation-is-signed 16 65536))

(defthm fq468-projection-circuit-product-word-is-the-signed-product
  (implies (and (unsigned-byte-p 16 activation) (unsigned-byte-p 10 weight))
           (equal (fq468-projection-native-product-word activation weight)
                  (loghead 26 (* (logext 16 activation) (logext 10 weight)))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-native-product-word 4vec-times 4vec-concat
                            4vec->upper 4vec->lower 4vec logapp)
                           (logext loghead fq468-projection-native-product-weight
                            fq468-projection-native-product-activation))))
  :rule-classes nil)

(defmacro fq468-define-projection-product-capture (tile)
  (let* ((index (str::natstr tile))
         (path (concatenate 'string
                 "u_machine.u_machine.u_six_layers.u_datapath.u_projection.u_shared_engine.u_engine.g_tile["
                 index "].u_tile."))
         (stem (concatenate 'string "FQ468-G50-PROJECTION-PRODUCT-TILE-" index "-"))
         (view (intern-in-package-of-symbol (concatenate 'string stem "PORTS") 'fq468))
         (data (intern-in-package-of-symbol (concatenate 'string stem "DATA") 'fq468))
         (spec (intern-in-package-of-symbol (concatenate 'string stem "SPEC") 'fq468))
         (algebra (intern-in-package-of-symbol (concatenate 'string stem "CAPTURE-ALGEBRA") 'fq468))
         (edge (intern-in-package-of-symbol (concatenate 'string stem "CAPTURES-THE-PRODUCT-WORD") 'fq468)))
    `(progn
       (defsvtv$ ,view :design *g50-board-design*
         :cycle-phases (list (make-svtv-cyclephase :inputs-free t :outputs-captured t))
         :stages
         ((:label low :inputs (("core_clk_i" 0))
           :overrides
           ((,(concatenate 'string path "op_valid_q") op-valid :cond valid-c :output valid-seen)
            (,(concatenate 'string path "activation_q") activation :cond act-c :output activation-seen)
            (,(concatenate 'string path "weight_q[0]") weight :cond weight-c :output weight-seen)))
          (:label rise :inputs (("core_clk_i" 1)))
          (:label after :inputs (("core_clk_i" 0))
           :outputs ((,(concatenate 'string path "product_q[0]") next-product)))))
       (def-svtv-data-export ,data)
       (make-event '(def-svtv-refinement ,view ,data :svtv-spec ,spec
                      :inclusive-overridekeys t :fsm g50-candidate-board-fsm))
       (make-event
        '(def-svtv-generalized-thm ,algebra
           :svtv ,view :svtv-spec ,spec :input-vars () :spec-override-vars ()
           :override-vars (activation weight) :override-var-bindings ((op-valid 1))
           :unsigned-byte-hyps t :output-vars (next-product)
           :enable (fq468-projection-native-product-word fq468-projection-native-product-weight
                    fq468-projection-native-product-activation)
           :concl (equal next-product (fq468-projection-native-product-word activation weight))))
       (make-event '(def-svtv-to-fsm-thm ,edge :svtv-spec-thmname ,algebra
                      :eliminate-override-vars :all :rule-classes nil)))))

(encapsulate nil
 (local (include-book "centaur/sv/svtv/svtv-generalize" :dir :system))
 (local (include-book "centaur/sv/svtv/svtv-to-fsm" :dir :system))
 (fq468-define-projection-product-capture 0)
 (fq468-define-projection-product-capture 1)
 (fq468-define-projection-product-capture 2)
 (fq468-define-projection-product-capture 3))
