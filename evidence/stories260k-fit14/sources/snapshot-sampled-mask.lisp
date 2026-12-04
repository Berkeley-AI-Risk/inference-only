(in-package "SV")
(include-book "observer-fetch-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "snapshot-half-clock" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-snapshot-observation-bit (bit) (if (bitp bit) bit (4vec-x)))
(defun s14-snapshot-observed-pair (r w high)
 (4vec-concat 1 (s14-snapshot-observation-bit r) (4vec-concat 1 (s14-snapshot-observation-bit w) high)))
(defun s14-snapshot-sampled-lanes (lanes pre)
 (if (endp lanes) 0
   (s14-snapshot-observed-pair (s14-probe-bit (nth 2 (car lanes)) pre)
                               (s14-probe-bit (nth 3 (car lanes)) pre) (s14-snapshot-sampled-lanes (cdr lanes) pre))))
(local (defthmd s14-snapshot-pair-known-iff
 (implies (4vec-p high)
  (equal (let ((val (s14-snapshot-observed-pair r w high))) (if (natp val) val :unobserved))
         (if (and (bitp r) (bitp w) (natp high)) (logapp 2 (+ r (* 2 w)) high) :unobserved)))
 :hints (("Goal" :cases ((equal r 0) (equal r 1) (equal w 0) (equal w 1))
    :in-theory (enable s14-snapshot-observed-pair s14-snapshot-observation-bit bitp
                       bitops::ash-is-expt-*-x logapp acl2::expt2 4vec-concat 4veclist-p 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))
(local (defthm s14-snapshot-sampled-lanes-always-four-valued
 (4vec-p (s14-snapshot-sampled-lanes lanes pre))
 :hints (("Goal" :induct (len lanes) :in-theory (enable s14-snapshot-sampled-lanes s14-snapshot-observed-pair)))))
(defund s14-snapshot-classify-strobes (v) (if (natp v) v :unobserved))
(local (defthm s14-snapshot-recursive-pair-class
 (implies (4vec-p high)
   (equal (s14-snapshot-classify-strobes (s14-snapshot-observed-pair r w high))
          (let ((h (s14-snapshot-classify-strobes high)))
           (if (and (bitp r) (bitp w) (natp h)) (logapp 2 (+ r (* 2 w)) h) :unobserved))))
 :hints (("Goal" :use s14-snapshot-pair-known-iff :in-theory (e/d (s14-snapshot-classify-strobes)
   (s14-snapshot-pair-known-iff s14-snapshot-observed-pair))))))
(defthmd s14-snapshot-original-observer-classifies-all-native-lanes
 (equal (s14-snapshot-classify-strobes (s14-snapshot-sampled-lanes lanes pre))
        (s14-sampled-storage-strobes lanes pre))
 :hints (("Goal" :induct (s14-snapshot-sampled-lanes lanes pre)
   :in-theory (union-theories '(s14-sampled-storage-strobes s14-snapshot-sampled-lanes 
       s14-snapshot-recursive-pair-class s14-snapshot-sampled-lanes-always-four-valued car-cons cdr-cons
       (:e s14-snapshot-classify-strobes) (:e natp) (:e equal)) (theory 'minimal-theory)))))
(defun s14-snapshot-code-bit (value)
 (svex-call '? (list (svex-call '=== (list value 0)) 0
                     (svex-call '? (list (svex-call '=== (list value 1)) 1 (svex-quote (4vec-x)))))))
(defthmd s14-snapshot-code-bit-reflects-knownness
 (equal (svex-eval (s14-snapshot-code-bit x) env) (s14-snapshot-observation-bit (svex-eval x env)))
 :hints (("Goal" :cases ((equal (svex-eval x env) 0) (equal (svex-eval x env) 1))
  :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-? 4vec-?* bool->vec
                     s14-snapshot-code-bit s14-snapshot-observation-bit bitp))))
(defun s14-snapshot-wire-expression (wire)
 (cond ((bitp wire) wire) ((stringp wire) (s14-snapshot-code-bit (s14-snapshot-pre-projection wire)))
       ((and (consp wire) (equal (car wire) "and"))
        (s14-snapshot-code-bit (svex-call 'bitand (list (s14-snapshot-wire-expression (cadr wire))
                                                      (s14-snapshot-wire-expression (caddr wire))))))
       (t (svex-quote (4vec-x)))))
(defun s14-snapshot-listed-wire (wire projected signed)
 (cond ((bitp wire) t)
       ((stringp wire) (and (hons-get wire projected) (hons-get wire signed)))
       ((and (consp wire) (equal (car wire) "and"))
        (and (s14-snapshot-listed-wire (cadr wire) projected signed) (s14-snapshot-listed-wire (caddr wire) projected signed)))
       (t nil)))
(defun s14-snapshot-observed-and (a b)
 (cond ((or (eql a 0) (eql b 0)) 0) ((and (eql a 1) (eql b 1)) 1) (t :unobserved)))
(local (defthm s14-snapshot-observed-and-bit
 (equal (s14-snapshot-observation-bit (4vec-bitand (s14-snapshot-observation-bit a) (s14-snapshot-observation-bit b)))
        (s14-snapshot-observation-bit (s14-snapshot-observed-and a b)))
 :hints (("Goal" :cases ((equal a 0) (equal a 1) (equal b 0) (equal b 1))
  :in-theory (enable s14-snapshot-observation-bit s14-snapshot-observed-and bitp)))))
(local (defthm s14-snapshot-coerce-observation
 (equal (s14-snapshot-observation-bit (if (bitp x) x :unobserved)) (s14-snapshot-observation-bit x))
 :hints (("Goal" :in-theory (enable s14-snapshot-observation-bit)))))
(local (defthm s14-snapshot-eval-bitwise-and
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))
(local (defthm s14-snapshot-eval-one-bit-literal
 (implies (bitp wire) (equal (svex-eval wire env) (s14-snapshot-observation-bit wire)))
 :hints (("Goal" :in-theory (enable svex-eval s14-snapshot-observation-bit bitp)))))
(local (defthm s14-snapshot-eval-literal-unknown
 (equal (svex-eval (svex-quote (4vec-x)) env) (s14-snapshot-observation-bit :unobserved))
 :hints (("Goal" :in-theory (enable svex-eval s14-snapshot-observation-bit bitp)))))
(local (defthm s14-snapshot-and-as-native-observation
 (equal (s14-snapshot-observation-bit (s14-snapshot-observed-and a b))
        (s14-snapshot-observation-bit (4vec-bitand (s14-snapshot-observation-bit a) (s14-snapshot-observation-bit b))))
 :hints (("Goal" :use s14-snapshot-observed-and-bit :in-theory (theory 'minimal-theory)))))
(local (defthm s14-snapshot-probe-by-kind
 (equal (s14-probe-bit wire v)
  (cond ((bitp wire) wire)
        ((stringp wire) (let ((q (cdr (hons-get wire v)))) (if (bitp q) q :unobserved)))
        ((and (consp wire) (equal (car wire) "and"))
         (s14-snapshot-observed-and (s14-probe-bit (cadr wire) v) (s14-probe-bit (caddr wire) v)))
        (t :unobserved)))
 :hints (("Goal" :expand (s14-probe-bit wire v) :in-theory (enable s14-snapshot-observed-and)))
 :rule-classes :definition))
(defthmd s14-snapshot-any-listed-wire-is-the-literal-observer-sample
 (implies (s14-snapshot-listed-wire wire (s14-snapshot-extra-table) (cadr (s14-machine-tables)))
  (equal (svex-eval (s14-snapshot-wire-expression wire) (s14-snapshot-state-env prior rst rx))
         (s14-snapshot-observation-bit (s14-probe-bit wire (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))))
 :hints (("Goal" :induct (s14-snapshot-wire-expression wire)
   :expand ((:with s14-snapshot-probe-by-kind (s14-probe-bit wire (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
   :in-theory (union-theories '(s14-snapshot-wire-expression s14-snapshot-listed-wire s14-snapshot-code-bit-reflects-knownness
     s14-observer-contact-projection-uses-the-original-signed-board-sample s14-snapshot-eval-bitwise-and
     s14-snapshot-eval-one-bit-literal s14-snapshot-eval-literal-unknown s14-snapshot-and-as-native-observation
     s14-snapshot-coerce-observation hons-get car-cons cdr-cons)
     (theory 'minimal-theory)))
  ))
(defun s14-snapshot-catalog-listed (lanes projected signed)
 (if (endp lanes) t
  (and (s14-snapshot-listed-wire (nth 2 (car lanes)) projected signed)
       (s14-snapshot-listed-wire (nth 3 (car lanes)) projected signed)
       (s14-snapshot-catalog-listed (cdr lanes) projected signed))))
(defun s14-snapshot-catalog-expression (lanes)
 (if (endp lanes) 0
   (svex-call 'concat (list 1 (s14-snapshot-wire-expression (nth 2 (car lanes)))
    (svex-call 'concat (list 1 (s14-snapshot-wire-expression (nth 3 (car lanes))) (s14-snapshot-catalog-expression (cdr lanes))))))))
(defthmd s14-snapshot-literal-catalog-yields-whole-native-sample
 (implies (s14-snapshot-catalog-listed lanes (s14-snapshot-extra-table) (cadr (s14-machine-tables)))
   (equal (svex-eval (s14-snapshot-catalog-expression lanes) (s14-snapshot-state-env prior rst rx))
          (s14-snapshot-sampled-lanes lanes (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
 :hints (("Goal" :induct (len lanes)
  :in-theory (e/d (s14-snapshot-catalog-expression s14-snapshot-sampled-lanes s14-snapshot-catalog-listed
               s14-snapshot-observed-pair svex-eval svexlist-eval svex-apply
               s14-snapshot-any-listed-wire-is-the-literal-observer-sample)
      (s14-snapshot-extra-table s14-machine-tables s14-snapshot-listed-wire s14-snapshot-wire-expression
       s14-snapshot-state-env s14-native-half-clock s14-snapshot-observation-bit s14-probe-bit 4vec-concat)))))

(defund s14-native-strobe-catalog () acl2::*s14-native-event-lanes*)
(defund s14-snapshot-fitted-strobe-expression () (s14-snapshot-catalog-expression (s14-native-strobe-catalog)))
(local (defthm s14-snapshot-all-94-catalog-names-resolve
 (s14-snapshot-catalog-listed (s14-native-strobe-catalog) (s14-snapshot-extra-table) (cadr (s14-machine-tables)))))
(defthmd s14-the-original-94-strobe-observer-is-a-function-of-only-low-clock-board-state
 (equal (s14-sampled-storage-strobes (s14-native-strobe-catalog) (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (s14-snapshot-classify-strobes (svex-eval (s14-snapshot-fitted-strobe-expression)
                                                (s14-snapshot-state-env prior rst rx))))
 :hints (("Goal" :use ((:instance s14-snapshot-original-observer-classifies-all-native-lanes
               (lanes (s14-native-strobe-catalog)) (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
            (:instance s14-snapshot-literal-catalog-yields-whole-native-sample (lanes (s14-native-strobe-catalog))))
          :in-theory (union-theories '(s14-snapshot-fitted-strobe-expression s14-snapshot-all-94-catalog-names-resolve)
                                     (theory 'minimal-theory)))))
