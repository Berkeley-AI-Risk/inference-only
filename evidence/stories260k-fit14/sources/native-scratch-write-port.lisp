; Equality of complete fitted address/data words supplies each individual
; bit installed by the native scratch macro. Substitute those labelled words
; into the original native register transition without requiring binary RAM.
(in-package "SV")

(include-book "native-scratch-write-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (acl2::set-slow-alist-action nil))

(local (defthm s14-scratch-counts-positive
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*)))
  (implies r (natp (cadr r))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e car) (:e cdr) (:e consp) (:e natp))
                               (theory 'minimal-theory))))))

(defun s14-scratch-low-1 (x) (4vec-concat 1 x 0))

(defun s14-scratch-bitlists-agree (xs ys en)
 (if (endp xs) (endp ys)
   (and (consp ys) (equal (s14-scratch-low-1 (svex-eval (car xs) en)) (s14-scratch-low-1 (svex-eval (car ys) en)))
        (s14-scratch-bitlists-agree (cdr xs) (cdr ys) en))))

(local (defthmd s14-scratch-empty-low-of-join
 (equal (s14-scratch-low-1 (4vec-concat 1 a x)) (s14-scratch-low-1 a))
 :hints (("Goal" :in-theory (enable s14-scratch-low-1 4vec-concat)))))

(local (defthmd s14-scratch-remaining-word-of-join
 (implies (4vec-p x) (equal (4vec-rsh 1 (4vec-concat 1 a x)) x))
 :hints (("Goal" :in-theory (enable 4vec-rsh 4vec-shift-core 4vec-concat)))))

(local (defthm s14-scratch-joined-low-one-and-rest
 (implies (and (4vec-p x) (4vec-p y) (equal (4vec-concat 1 a x) (4vec-concat 1 b y)))
      (and (equal (s14-scratch-low-1 a) (s14-scratch-low-1 b)) (equal x y))) :rule-classes nil
 :hints (("Goal" :use ((:instance s14-scratch-empty-low-of-join)
    (:instance s14-scratch-empty-low-of-join (a b) (x y)) (:instance s14-scratch-remaining-word-of-join)
    (:instance s14-scratch-remaining-word-of-join (a b) (x y)))
    :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local (defthmd s14-scratch-physical-cons-eval
 (equal (svex-eval (s14-native-scratch-pack (cons a tail)) en)
        (4vec-concat 1 (svex-eval a en) (svex-eval (s14-native-scratch-pack tail) en)))
 :hints (("Goal" :in-theory (e/d (s14-native-scratch-pack svex-eval svexlist-eval svex-apply) (4vec-concat))))))

(local (defthm s14-pack-nonempty-cons (implies (consp xs) (equal (cons (car xs) (cdr xs)) xs))))

(local (defthm s14-pack-eval-is-a-word (4vec-p (svex-eval x env))))

(local (defthm s14-scratch-two-packings-share-both-head-and-tail
 (implies (and (consp xs) (consp ys)
    (equal (svex-eval (s14-native-scratch-pack xs) en) (svex-eval (s14-native-scratch-pack ys) en)))
  (and (equal (s14-scratch-low-1 (svex-eval (car xs) en)) (s14-scratch-low-1 (svex-eval (car ys) en)))
       (equal (svex-eval (s14-native-scratch-pack (cdr xs)) en) (svex-eval (s14-native-scratch-pack (cdr ys)) en))))
 :rule-classes nil
 :hints (("Goal" :use ((:instance s14-scratch-joined-low-one-and-rest 
    (a (svex-eval (car xs) en)) (b (svex-eval (car ys) en)) 
    (x (svex-eval (s14-native-scratch-pack (cdr xs)) en))
    (y (svex-eval (s14-native-scratch-pack (cdr ys)) en)))
    (:instance s14-scratch-physical-cons-eval (a (car xs)) (tail (cdr xs)))
    (:instance s14-scratch-physical-cons-eval (a (car ys)) (tail (cdr ys))))
    :in-theory (union-theories '(s14-pack-nonempty-cons s14-pack-eval-is-a-word) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-proved-packing-supplies-every-bit
 (implies (and (equal (len xs) (len ys))
           (equal (svex-eval (s14-native-scratch-pack xs) en) (svex-eval (s14-native-scratch-pack ys) en)))
          (s14-scratch-bitlists-agree xs ys en))
 :hints (("Goal" :induct (s14-scratch-bitlists-agree xs ys en)
   :in-theory (e/d (s14-scratch-bitlists-agree len) (s14-native-scratch-pack svex-eval s14-scratch-low-1)))
  (and stable-under-simplificationp '(:use s14-scratch-two-packings-share-both-head-and-tail)))))

(local (defthmd s14-scratch-bitlist-split
 (implies (equal (len xs) (len ys))
   (equal (s14-scratch-bitlists-agree (append xs p) (append ys q) env)
          (and (s14-scratch-bitlists-agree xs ys env) (s14-scratch-bitlists-agree p q env))))
 :hints (("Goal" :induct (s14-scratch-bitlists-agree xs ys env)
    :in-theory (e/d (s14-scratch-bitlists-agree binary-append) (s14-scratch-low-1 svex-eval))))))

(local (defun s14-pack-index-induct (n xs ys)
 (if (or (zp n) (endp xs) (endp ys)) nil (s14-pack-index-induct (1- n) (cdr xs) (cdr ys)))))

(local (defthmd s14-scratch-selected-bit-has-the-same-value
 (implies (and (s14-scratch-bitlists-agree xs ys env) (natp n) (< n (len xs)))
  (equal (s14-scratch-low-1 (svex-eval (nth n xs) env)) (s14-scratch-low-1 (svex-eval (nth n ys) env))))
 :hints (("Goal" :induct (s14-pack-index-induct n xs ys)
    :in-theory (e/d (s14-scratch-bitlists-agree len nth) (svex-eval s14-scratch-low-1))))))

(defun s14-scratch-cell-lanes (bank width cell realp)
 (if (eql width 4)
      (list (car (s14-native-scratch-ordered-di bank cell 4 0 4 realp))
            (car (s14-native-scratch-ordered-di bank cell 4 1 4 realp))
            (car (s14-native-scratch-ordered-di bank cell 4 2 4 realp))
            (car (s14-native-scratch-ordered-di bank cell 4 3 4 realp)))
   (s14-native-scratch-ordered-di bank cell width 0 width realp)))

(local (defthmd s14-scratch-literal-row-data-steps
 (implies (not (zp n)) (equal (s14-native-scratch-row-data bank w n realp)
      (append (s14-scratch-cell-lanes bank w (1- n) realp) (s14-native-scratch-row-data bank w (1- n) realp))))
 :hints (("Goal" :expand (s14-native-scratch-row-data bank w n realp)
  :in-theory (union-theories '(s14-scratch-cell-lanes) (theory 'minimal-theory))))))

(local (defthm s14-scratch-bits-have-fixed-control-length
 (equal (len (s14-native-scratch-ordered-di bank cell width plane n realp))
        (if (zp n) 0 (if (eql width 4) 1 (nfix n))))
 :hints (("Goal" :induct (s14-native-scratch-ordered-di bank cell width plane n realp)
    :in-theory (e/d (s14-native-scratch-ordered-di len)
     (s14-native-scratch-form s14-native-scratch-cell-reg s14-native-scratch-write-parts s14-native-scratch-part-find
      s14-native-scratch-direct-data))))))

(local (defthm s14-scratch-both-cell-routes-have-equal-length
 (equal (len (s14-scratch-cell-lanes bank w cell t)) (len (s14-scratch-cell-lanes bank w cell nil)))
 :hints (("Goal" :in-theory (union-theories '(s14-scratch-cell-lanes s14-scratch-bits-have-fixed-control-length len car-cons cdr-cons (:e consp) (:e zp) (:e len) (:e equal) (:e binary-+)) (theory 'minimal-theory))))))

(local (defthm s14-scratch-two-row-routes-have-equal-length
 (equal (len (s14-native-scratch-row-data bank w n t)) (len (s14-native-scratch-row-data bank w n nil)))
 :hints (("Goal" :induct (s14-native-scratch-row-data bank w n nil)
    :in-theory (union-theories '(s14-native-scratch-row-data s14-scratch-bits-have-fixed-control-length acl2::len-of-append len (:e len) (:e equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defun s14-scratch-reverse-slices (n) (if (zp n) nil (cons (1- n) (s14-scratch-reverse-slices (1- n))))))

(local (defund s14-scratch-row-bits-ok (k w n env)
 (s14-scratch-bitlists-agree (s14-native-scratch-row-data k w n t) (s14-native-scratch-row-data k w n nil) env)))

(local (defthm s14-scratch-row-one-predecessor
 (implies (and (not (zp n)) (s14-scratch-row-bits-ok k w n env))
   (and (s14-scratch-row-bits-ok k w (1- n) env)
        (s14-scratch-bitlists-agree (s14-scratch-cell-lanes k w (1- n) t) (s14-scratch-cell-lanes k w (1- n) nil) env)))
 :rule-classes nil
 :hints (("Goal" :use ((:instance s14-scratch-literal-row-data-steps (bank k) (realp t))
     (:instance s14-scratch-literal-row-data-steps (bank k) (realp nil))
   (:instance s14-scratch-bitlist-split (xs (s14-scratch-cell-lanes k w (1- n) t)) (ys (s14-scratch-cell-lanes k w (1- n) nil))
     (p (s14-native-scratch-row-data k w (1- n) t)) (q (s14-native-scratch-row-data k w (1- n) nil))))
   :in-theory (union-theories '(s14-scratch-row-bits-ok s14-scratch-bitlist-split s14-scratch-both-cell-routes-have-equal-length)
       (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-row-bits-contain-selected-cell
 (implies (and (natp n) (natp cell) (< cell n) (s14-scratch-row-bits-ok k w n env))
  (s14-scratch-bitlists-agree (s14-scratch-cell-lanes k w cell t) (s14-scratch-cell-lanes k w cell nil) env))
 :hints (("Goal" :induct (s14-scratch-reverse-slices n) :in-theory
   (disable s14-scratch-bitlists-agree s14-scratch-cell-lanes))
  ("Subgoal *1/2" :use s14-scratch-row-one-predecessor :cases ((equal cell (1- n)))))))

(local (defthmd s14-scratch-row-packing-implies-cell-packing
 (implies (and (natp n) (natp cell) (< cell n)
         (s14-scratch-bitlists-agree (s14-native-scratch-row-data bank w n t) (s14-native-scratch-row-data bank w n nil) en))
      (s14-scratch-bitlists-agree (s14-scratch-cell-lanes bank w cell t) (s14-scratch-cell-lanes bank w cell nil) en))
 :hints (("Goal" :use ((:instance s14-scratch-row-bits-contain-selected-cell (k bank) (env en)))
    :in-theory (union-theories '(s14-scratch-row-bits-ok) (theory 'minimal-theory))))))

(defthmd s14-every-individual-scratch-write-macro-receives-its-labelled-address-and-data
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (w (caddr r)))
  (implies (and r (natp cell) (< cell (cadr r)))
   (and (equal (svex-eval (s14-native-scratch-base-ref bank w) en) (svex-eval (s14-native-scratch-labelled-base bank w) en))
        (s14-scratch-bitlists-agree (s14-scratch-cell-lanes bank w cell t) (s14-scratch-cell-lanes bank w cell nil) en))))
 :hints (("Goal" :use ((:instance s14-all-fourteen-scratch-writes-derive-address-and-data-from-physical-pins (k bank) (env en))
       (:instance s14-scratch-proved-packing-supplies-every-bit
           (xs (s14-native-scratch-row-data bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) (cadr (assoc-eq bank acl2::*s14-scratch-layout*)) t))
           (ys (s14-native-scratch-row-data bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) (cadr (assoc-eq bank acl2::*s14-scratch-layout*)) nil)))
       (:instance s14-scratch-row-packing-implies-cell-packing (w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
              (n (cadr (assoc-eq bank acl2::*s14-scratch-layout*)))))
    :in-theory (union-theories '(s14-scratch-route-agrees s14-scratch-counts-positive s14-scratch-two-row-routes-have-equal-length)
         (theory 'minimal-theory)) :do-not-induct t)))

(local (defthmd s14-scratch-selected-bit-outside-list-is-shared
 (implies (and (s14-scratch-bitlists-agree xs ys env) (equal (len xs) (len ys)))
   (equal (s14-scratch-low-1 (svex-eval (nth n xs) env)) (s14-scratch-low-1 (svex-eval (nth n ys) env))))
 :hints (("Goal" :induct (s14-pack-index-induct n xs ys)
  :in-theory (e/d (s14-scratch-bitlists-agree len nth) (svex-eval s14-scratch-low-1))))))

(local (defthmd s14-scratch-one-bit-update-ignores-higher-input-bits
 (equal (4vec-part-install addr 1 old (s14-scratch-low-1 value)) (4vec-part-install addr 1 old value))
 :hints (("Goal" :in-theory (enable s14-scratch-low-1 4vec-part-install 4vec-concat)))))

(local (defthmd s14-scratch-part-eval
 (equal (svex-eval (svex-call 'partinst (list a 1 old d)) env)
        (4vec-part-install (svex-eval a env) 1 (svex-eval old env) (svex-eval d env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-install))))))

(local (defthmd s14-scratch-part-semantic-congruence
 (implies (and (equal a b) (equal before1 before2) (equal (s14-scratch-low-1 v) (s14-scratch-low-1 w)))
    (equal (4vec-part-install a 1 before1 v) (4vec-part-install b 1 before2 w)))
 :hints (("Goal" :use ((:instance s14-scratch-one-bit-update-ignores-higher-input-bits (addr a) (old before1) (value v))
                      (:instance s14-scratch-one-bit-update-ignores-higher-input-bits (addr b) (old before2) (value w)))
   :in-theory (theory 'minimal-theory)))) )

(local (defthmd s14-scratch-integer-literal-eval
 (implies (integerp n) (equal (svex-eval n env) n))
 :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val svex-fix 4vec-p 4vec-fix)))))

(local (defthmd s14-scratch-index-addend-equality
 (implies (equal (svex-eval a env) (svex-eval b env))
   (equal (svex-eval (s14-native-scratch-write-index a i) env) (svex-eval (s14-native-scratch-write-index b i) env)))
 :hints (("Goal" :in-theory (e/d (s14-native-scratch-write-index s14-native-scratch-sdp-addr-term
        s14-public-limit-term svex-eval svexlist-eval svex-apply) (4vec-concat 4vec-plus)) :do-not-induct t))))

(local (defthmd s14-scratch-byte-installs-respect-address-and-bits
 (implies (and (equal (svex-eval a env) (svex-eval b env)) (s14-scratch-bitlists-agree xs ys env) (equal (len xs) (len ys)))
  (equal (svex-eval (s14-scratch-apply-byte-lanes n width a xs old) env)
         (svex-eval (s14-scratch-apply-byte-lanes n width b ys old) env)))
 :hints (("Goal" :induct (s14-scratch-reverse-slices n)
    :in-theory (e/d (s14-scratch-reverse-slices s14-scratch-apply-byte-lanes s14-scratch-part-eval)
          (svex-eval s14-native-scratch-write-index s14-scratch-bitlists-agree 4vec-part-install)))
     ("Subgoal *1/2" :use (
          (:instance s14-scratch-part-semantic-congruence
             (a (svex-eval (s14-native-scratch-write-index a (logxor (- width n) (- width 8))) env))
             (b (svex-eval (s14-native-scratch-write-index b (logxor (- width n) (- width 8))) env))
             (before1 (svex-eval (s14-scratch-apply-byte-lanes (1- n) width a xs old) env))
             (before2 (svex-eval (s14-scratch-apply-byte-lanes (1- n) width b ys old) env))
             (v (svex-eval (nth (logxor (- width n) (- width 8)) xs) env))
             (w (svex-eval (nth (logxor (- width n) (- width 8)) ys) env)))
          (:instance s14-scratch-index-addend-equality (i (logxor (- width n) (- width 8))))
          (:instance s14-scratch-selected-bit-outside-list-is-shared (n (logxor (- width n) (- width 8)))))))))

(defun s14-scratch-applied-cell (bank cell width plane base lanes)
 (let* ((old (s14-native-scratch-raw-old bank cell width plane))
        (ce (s14-native-scratch-we bank))
        (written (if (eql width 4) (svex-call 'partinst (list base 1 old (nth plane lanes)))
          (s14-scratch-apply-byte-lanes width width base lanes old))))
   (s14-public-limit-term (s14-native-scratch-cell-limit width) (svex-call '?* (list ce written old)))))

(local (defthmd s14-scratch-qualified-applied-cell-agrees
 (implies (and (equal (svex-eval a env) (svex-eval b env)) (s14-scratch-bitlists-agree xs ys env) (equal (len xs) (len ys)))
  (equal (svex-eval (s14-scratch-applied-cell bank cell width plane a xs) env)
         (svex-eval (s14-scratch-applied-cell bank cell width plane b ys) env)))
 :hints (("Goal" :use ((:instance s14-scratch-part-semantic-congruence (a (svex-eval a env)) (b (svex-eval b env))
    (before1 (svex-eval (s14-native-scratch-raw-old bank cell width plane) env))
    (before2 (svex-eval (s14-native-scratch-raw-old bank cell width plane) env))
    (v (svex-eval (nth plane xs) env)) (w (svex-eval (nth plane ys) env)))
      (:instance s14-scratch-selected-bit-outside-list-is-shared (n plane))
      (:instance s14-scratch-byte-installs-respect-address-and-bits (n width) (old (s14-native-scratch-raw-old bank cell width plane))))
   :in-theory (e/d (s14-scratch-applied-cell s14-public-limit-term svex-eval svexlist-eval svex-apply s14-scratch-part-eval)
       (s14-scratch-apply-byte-lanes s14-scratch-low-1 s14-scratch-bitlists-agree s14-native-scratch-raw-old
        s14-native-scratch-we s14-native-scratch-cell-limit 4vec-part-install 4vec-concat 4vec-?*)) :do-not-induct t))))

(local (defthmd s14-scratch-registered-plane-representation
 (implies (and (natp plane) (< plane (if (eql width 4) 4 1)))
    (equal (s14-scratch-lane-write-form bank cell width plane)
      (s14-scratch-applied-cell bank cell width plane (s14-native-scratch-base-ref bank width)
             (s14-scratch-cell-lanes bank width cell t))))
 :hints (("Goal" :cases ((equal plane 0) (equal plane 1) (equal plane 2) (equal plane 3))
   :in-theory (e/d (s14-scratch-lane-write-form s14-scratch-applied-cell s14-scratch-cell-lanes)
       (s14-scratch-apply-byte-lanes s14-native-scratch-base-ref s14-native-scratch-ordered-di s14-native-scratch-we
        s14-native-scratch-raw-old s14-native-scratch-cell-limit s14-public-limit-term svex-call)) :do-not-induct t))))

(defun s14-scratch-write-from-named-pins (bank cell width plane)
 (s14-scratch-applied-cell bank cell width plane (s14-native-scratch-labelled-base bank width)
                        (s14-scratch-cell-lanes bank width cell nil)))

(defthmd s14-every-live-scratch-storage-vector-is-updated-by-the-entire-labelled-physical-port
 (let* ((w (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
        (key (s14-public-register-key (s14-native-scratch-path bank cell (s14-native-scratch-cell-reg w plane)))))
  (implies (and (bitp rx) (s14-scratch-layout-cell-ok bank cell plane))
    (equal (svex-env-lookup key (s14-public-native-high prior 1 rx))
           (svex-eval (s14-scratch-write-from-named-pins bank cell w plane) (s14-public-native-base 1 rx prior)))))
 :hints (("Goal" :use (s14-all-physical-scratch-writes-are-computed-from-original-native-ram
    (:instance s14-every-individual-scratch-write-macro-receives-its-labelled-address-and-data (en (s14-public-native-base 1 rx prior)))
    (:instance s14-scratch-qualified-applied-cell-agrees (env (s14-public-native-base 1 rx prior))
       (width (caddr (assoc-eq bank acl2::*s14-scratch-layout*)))
       (a (s14-native-scratch-base-ref bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
       (b (s14-native-scratch-labelled-base bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
       (xs (s14-scratch-cell-lanes bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) cell t))
       (ys (s14-scratch-cell-lanes bank (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) cell nil))))
   :in-theory (union-theories '(s14-scratch-layout-cell-ok s14-scratch-registered-plane-representation
       s14-scratch-both-cell-routes-have-equal-length s14-scratch-write-from-named-pins) (theory 'minimal-theory)) :do-not-induct t)))
