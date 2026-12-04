(in-package "SV")
(include-book "routed-product-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
; Only these source fields exceed the fitted DSP lane on a consuming opcode.
; All other terms fit by the signedness and width of the selected native field.
(defun s14-model-widths-for-selected-product (pc words)
 (cond ((member-equal pc '(4 61 92)) (signed-byte-p 47 (nth 1 words)))
       ((member-equal pc '(7 64 81 95)) (signed-byte-p 47 (nth 0 words)))
       ((member-equal pc '(54 85)) (signed-byte-p 16 (nth 2 words)))
       ((equal pc 78) (signed-byte-p 33 (nth 1 words)))
       ((equal pc 79) (and (signed-byte-p 47 (nth 0 words)) (signed-byte-p 33 (nth 1 words))))
       (t t)))
(defun s14-product-range-template (pc payload)
 (let ((kind (s14-routed-product-kind pc)) (v (s14-genuine-multiply-operands pc payload)))
  (implies (and kind (unsigned-byte-p acl2::*s14-fast-payload-width* payload))
   (equal (s14-mapped-multiply-operands-fit kind v) (s14-model-widths-for-selected-product pc v)))))
(defun s14-fitted-product-width-events (n)
 (if (zp n) nil
  (let* ((pc (1- n)) (leaf (acl2::packn-pos (list 's14-product-raw-width-site- pc) 's14-product-range-template))
         (current (acl2::packn-pos (list 's14-product-width-through- n) 's14-product-range-template))
         (prior (acl2::packn-pos (list 's14-product-width-through- pc) 's14-product-range-template)))
   (append (s14-fitted-product-width-events pc)
          (list (if (member-equal pc '(43 51))
                 `(local (defthm ,leaf (s14-product-range-template ,pc payload)
                   :hints (("Goal" :cases ((equal (s14-fast-source-word ,(if (equal pc 43) "kc-selected" "vc-selected") payload) 1))
                       :in-theory (e/d (s14-product-range-template s14-genuine-multiply-operands s14-fast-role-values
                         s14-fast-role-value s14-role-name s14-mapped-multiply-operands-fit s14-model-widths-for-selected-product)
                         (s14-fast-source-word logext loghead unsigned-byte-p signed-byte-p)) :do-not-induct t))
                    :rule-classes nil))
                 `(local (fgl::def-fgl-thm ,leaf (s14-product-range-template ,pc payload) :rule-classes nil)))
          `(local (defthm ,current (implies (and (natp pc) (< pc ,n)) (s14-product-range-template pc payload))
               :hints (("Goal" :cases ((equal pc ,pc)) :use ,(if (zp pc) (list leaf) (list prior leaf))
                  :in-theory (e/d (natp) (s14-product-range-template)))) :rule-classes nil))
)))))
(make-event (cons 'progn (s14-fitted-product-width-events 104)))
(defthmd s14-all-34-fitted-products-require-model-widths-on-only-eleven-sites
 (implies (and (natp pc) (< pc 104)) (s14-product-range-template pc payload))
 :hints (("Goal" :use s14-product-width-through-104 :in-theory (theory 'minimal-theory))))
(defthmd s14-actual-product-fields-meet-the-declared-width
 (unsigned-byte-p acl2::*s14-fast-payload-width* (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated))
 :hints (("Goal" :in-theory (e/d (s14-product-pre-edge-fields s14-delivery-native-source-payload
          s14-delivery-full-physical-bus-is-integer-of-declared-width)
       (s14-delivery-pack s14-delivery-base-words s14-product-native-rom-words s14-product-cache-return
        s14-product-cache-contacts unsigned-byte-p)))))
(defthm s14-original-model-widths-at-eleven-sites-suffice-for-all-native-multipliers
 (let* ((decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))
        (words (s14-m1-multiply-source-words decoded ram (acl2::stories260k-fixed-rom) tape)))
  (implies (s14-product-original-state-p pc i j k ell pos storage ext ks vs ram tape)
   (equal (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc) words)
          (s14-model-widths-for-selected-product pc words))))
 :hints (("Goal" :use (s14-all-34-native-product-operand-buses-are-from-the-original-stored-words
         s14-actual-product-fields-meet-the-declared-width
         (:instance s14-all-34-fitted-products-require-model-widths-on-only-eleven-sites
             (payload (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated))))
       :in-theory (union-theories '(s14-product-original-state-p s14-product-issue-domain s14-product-range-template
         unsigned-byte-p integer-range-p natp) (theory 'minimal-theory)) :do-not-induct t)) :rule-classes nil)
