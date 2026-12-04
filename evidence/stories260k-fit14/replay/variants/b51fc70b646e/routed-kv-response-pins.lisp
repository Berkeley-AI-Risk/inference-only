(in-package "SV")
(include-book "routed-kv-read-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-wire" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defund s14-kv-post-pin-form (wire)
   (s14-public-rising-form (svex-lookup wire (caddr (s14-machine-tables)))
                           (car (s14-machine-tables)) (cadddr (s14-machine-tables)))))

(local
 (defthmd s14-kv-post-pin-reads-the-sampled-board-equation
   (implies (and (bitp rx) (svex-lookup wire (caddr (s14-machine-tables))))
     (equal (svex-env-lookup wire (s14-public-native-post prior 1 rx))
            (svex-eval (s14-kv-post-pin-form wire) (s14-public-native-base 1 rx prior))))
   :hints (("Goal"
     :use ((:instance s14-public-rising-form-meaning
             (rst 1) (rhs (svex-lookup wire (caddr (s14-machine-tables))))
             (seq (car (s14-machine-tables))) (params (cadddr (s14-machine-tables)))))
     :in-theory (union-theories '(s14-kv-post-pin-form s14-public-native-base s14-public-base-env
         s14-public-native-post s14-native-observed-rise s14-native-half-clock
         svex-env-lookup-of-svex-alist-eval s14-public-static-params-are-an-env
         car-cons cdr-cons mv-nth (:e mv-nth) (:e zp) (:e bitp))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defund s14-kv-post-pin-matches-register (v bank plane)
   (let ((wire (m5d-kv-do-pin v bank plane)))
     (and (svex-lookup wire (caddr (s14-machine-tables)))
          (equal (m5d-kv-specialize (s14-kv-post-pin-form wire)) (m5d-kv-q-term v bank plane))))))

(local
 (defun s14-kv-post-pins-match-registers (v bank n)
   (if (zp n)
       t
     (and (s14-kv-post-pin-matches-register v bank (1- n))
          (s14-kv-post-pins-match-registers v bank (1- n))))))

(local
 (defthmd s14-kv-catalog-check-covers-each-response-pin
   (implies (and (natp plane) (natp n) (< plane n) (s14-kv-post-pins-match-registers v bank n))
     (s14-kv-post-pin-matches-register v bank plane))
   :hints (("Goal" :induct (s14-kv-post-pins-match-registers v bank n)
     :in-theory (enable s14-kv-post-pins-match-registers)))))

(local
 (defthmd s14-kv-all-64-physical-post-pins-match-their-registers
   (implies (and (booleanp v) (bitp bank) (natp plane) (< plane 16))
     (s14-kv-post-pin-matches-register v bank plane))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
     :use ((:instance s14-kv-catalog-check-covers-each-response-pin (n 16)))
     :in-theory (union-theories '(booleanp bitp (:e equal) (:e natp)
                       (:e s14-kv-post-pins-match-registers))
                  (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-kv-low-slice-evaluates-to-one-response-bit
   (equal (svex-eval (s14-public-limit-term 1 term) env) (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))

(defthmd s14-fit14-each-kv-response-pin-is-the-actual-captured-bit
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16))
    (equal (svex-env-lookup (m5d-kv-do-pin v bank plane) (s14-public-native-post prior 1 rx))
           (m5d-kv-raw-response-bit v bank plane (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use (s14-kv-all-64-physical-post-pins-match-their-registers
          (:instance s14-kv-post-pin-reads-the-sampled-board-equation
             (wire (m5d-kv-do-pin v bank plane)))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-kv-post-pin-form (m5d-kv-do-pin v bank plane))))
          (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment
             (term (s14-public-register-form (m5d-kv-s14-path v bank plane "bp_reg_sync"))))
          (:instance s14-public-fitted-register-on-the-real-rising-edge
             (name (m5d-kv-s14-path v bank plane "bp_reg_sync")) (rst 1)))
    :in-theory (union-theories '(s14-kv-post-pin-matches-register m5d-kv-q-term
          m5d-kv-raw-response-bit svex-rewrite-top-correct s14-kv-low-slice-evaluates-to-one-response-bit
          (:e bitp))
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
