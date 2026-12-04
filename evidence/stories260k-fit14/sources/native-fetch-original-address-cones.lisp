(in-package "SV")

(include-book "native-fetch-rotary-cursor-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "registered-rom-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "snapshot-fields" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun s14-fetch-core-wire-names (names)
  (if (endp names) nil
    (cons (concatenate 'string "chip/service/core/" (car names))
          (s14-fetch-core-wire-names (cdr names)))))

(defund s14-fetch-original-physical-token-term ()
  (s14-effect-word-expression (s14-fetch-core-wire-names
      '("token_operand[0]" "token_operand[1]" "token_operand[2]" "token_operand[3]"
        "token_operand[4]" "token_operand[5]" "token_operand[6]" "token_operand[7]"
        "token_operand[8]" "token_operand[9]"))))

(defund s14-fetch-original-address-bindings ()
  (let* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
         (i (nth 4 old))
         (i-binding (list (cons "i" i))))
    (list (cons "pc" (nth 2 old))
          (cons "product" (with-fast-alist i-binding (svex-compose *s14-stride-actual* i-binding)))
          (cons "i" i) (cons "j" (nth 5 old)) (cons "ell" (nth 7 old)) (cons "pos" (nth 8 old))
          (cons "token" (s14-fetch-original-physical-token-term)))))


(defun s14-fetch-physical-rom-address-wires (family)
  (let ((outputs acl2::*s14-rom-address-outputs*))
    (s14-fetch-core-wire-names (if (eq family :weights) (take 18 outputs) (nthcdr 22 outputs)))))

(defund s14-fetch-physical-rom-address-term (family)
  (if (eq family :weights)
      (nth 19 (s14-snapshot-field-equations))
    (s14-effect-word-expression (s14-fetch-physical-rom-address-wires family))))

(defund s14-fetch-expected-rom-address-term (family)
  (let ((bindings (s14-fetch-original-address-bindings)))
    (with-fast-alist bindings
      (svex-rewrite-top
       (svex-compose
        (if (eq family :weights) (car *s14-native-rom-address-table*)
          (svex-call 'rsh (list 4 (cadr *s14-native-rom-address-table*))))
        bindings)))))

(defund s14-fetch-rom-phase-guard (family)
  (let* ((old (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
         (pc (nth 2 old)) (age (nth 3 old))
         (zero (m5d-vg-test '=== age 0)))
    (if (eq family :weights)
        (svex-call 'bitor
           (list (m5d-vg-all (list zero
                 (s14-public-bit-difference pc 1)
                 (s14-fetch-rotary-at-one-of-the-sites pc *s14-weight-sites*)))
                 (m5d-vg-all (list (m5d-vg-test '=== age 1)
                                    (s14-fetch-rotary-at-one-of-the-sites pc *s14-embed-sites*)))))
      (m5d-vg-all (list zero (s14-fetch-rotary-at-one-of-the-sites pc *s14-rotary-sites*))))))

(defund s14-fetch-original-rom-address-miter (family)
  (m5d-kv-specialize
    (s14-effect-when-equal (s14-fetch-rom-phase-guard family) 1
      (s14-public-bit-difference (s14-fetch-physical-rom-address-term family)
                                 (s14-fetch-expected-rom-address-term family)) 0)))

(defund s14-fetch-original-rom-address-masks (family)
  (m5d-vg-masks
   (svexlist-variable-mask-alist
    (list (m5d-kv-specialize (s14-fetch-rom-phase-guard family))
          (m5d-kv-specialize (s14-fetch-expected-rom-address-term family))
          (m5d-kv-specialize (s14-fetch-physical-rom-address-term family))))))

(defun s14-fetch-check-original-rom-address (family name)
  (declare (xargs :mode :program))
  (let* ((term (s14-fetch-original-rom-address-miter family))
         (masks (s14-fetch-original-rom-address-masks family))
         (proof (s14-public-proof-for-difference term masks)))
    `(defthmd ,name
       (implies (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks ',family))
         (equal (svex-eval (s14-fetch-original-rom-address-miter ',family) env) 0))
       :hints (("Goal"
         :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
                 (term (s14-fetch-original-rom-address-miter ',family))
                 (bools (s14-fetch-original-rom-address-masks ',family)) (proof ',proof)))
         :in-theory (union-theories '((:e s14-fetch-original-rom-address-miter)
                     (:e s14-fetch-original-rom-address-masks)
                     (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                    (theory 'minimal-theory))
         :do-not-induct t)))))

(make-event (value (s14-fetch-check-original-rom-address :weights
                     's14-fitted-weight-address-compares-to-the-proved-instruction-address)))
(make-event (value (s14-fetch-check-original-rom-address :rotary
                     's14-fitted-rotary-address-compares-to-the-proved-instruction-address)))
