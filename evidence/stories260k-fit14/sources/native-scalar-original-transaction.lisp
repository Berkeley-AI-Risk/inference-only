; The live original instruction creates a proper address and an integer value.
(in-package "SV")

(include-book "native-joint-scratch-decode" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defthm s14-scalar-frame-original-index-is-integer
 (integerp (acl2::tp-index x env))
 :hints (("Goal" :in-theory (e/d (acl2::tp-index mod) (acl2::tp-get))))))

(local (defthm s14-scalar-frame-original-read-is-integer
 (integerp (acl2::tp-read addr ram rom tape))
 :hints (("Goal" :in-theory (e/d (acl2::tp-read) (acl2::tp-get))))))

(local
 (defthmd s14-scalar-frame-available-operand-is-an-integer
   (implies (and (natp i) (< i (len operands)))
     (integerp (cadr (nth i (acl2::tp-args operands env ram rom tape)))))
   :hints (("Goal" :induct (nth i operands)
     :in-theory (e/d (acl2::tp-args nth len)
                    (acl2::tp-index acl2::tp-address acl2::tp-read))))))

(local
 (defthm s14-scalar-frame-source-index-list-is-proper
   (true-listp (acl2::tp-indices indices env))
   :hints (("Goal" :in-theory (e/d (acl2::tp-indices) (acl2::tp-index))))))

(local
 (defthm s14-scalar-frame-source-address-is-a-nonempty-list
   (and (consp (acl2::tp-address address env))
        (true-listp (acl2::tp-address address env)))
   :hints (("Goal" :in-theory (enable acl2::tp-address)))))

(local
 (defun s14-scalar-frame-value-arity (op)
   (case op
     ((:copy :abs :isqrt :sat) 1)
     ((:add :sub :mul :div :max) 2)
     ((:mac :msub :sign-select) 3)
     (:winner 4)
     (otherwise 0))))

(local
 (defthm s14-scalar-frame-root-iteration-is-natural
   (natp (acl2::tp-root-iter n bit acc))
   :hints (("Goal" :in-theory (enable acl2::tp-root-iter)))))

(local
 (defthm s14-scalar-frame-nth-one-is-cadr
   (equal (nth 1 xs) (cadr xs))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthmd s14-scalar-frame-decoded-op-with-its-operands-has-an-integer-value
   (let ((args (acl2::tp-args operands env ram rom tape)))
     (implies (<= (s14-scalar-frame-value-arity op) (len operands))
       (integerp (acl2::tp-value op args))))
   :hints (("Goal"
     :use ((:instance s14-scalar-frame-available-operand-is-an-integer (i 0))
           (:instance s14-scalar-frame-available-operand-is-an-integer (i 1))
           (:instance s14-scalar-frame-available-operand-is-an-integer (i 2))
           (:instance s14-scalar-frame-available-operand-is-an-integer (i 3)))
     :in-theory (e/d (s14-scalar-frame-value-arity acl2::tp-value)
                    (acl2::tp-root-iter acl2::tp-args))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-scalar-frame-instruction-table-is-typed (program)
   (if (endp program) t
     (and (<= (s14-scalar-frame-value-arity (caar program)) (len (cddar program)))
          (s14-scalar-frame-instruction-table-is-typed (cdr program))))))

(local (assert-event (s14-scalar-frame-instruction-table-is-typed *s14-pc-insns*)))

(local
 (defthmd s14-scalar-frame-instruction-table-types-a-listed-instruction
   (implies (and (natp pc) (< pc (len program))
                 (s14-scalar-frame-instruction-table-is-typed program))
     (<= (s14-scalar-frame-value-arity (car (nth pc program))) (len (cddr (nth pc program)))))
   :hints (("Goal" :induct (nth pc program)
     :in-theory (e/d (s14-scalar-frame-instruction-table-is-typed nth len)
                    (s14-scalar-frame-value-arity))))))

(local
 (defthmd s14-scalar-frame-literal-decoded-transaction-has-typed-store-data
   (let* ((ins (car decoded))
          (tx (acl2::tp-transaction decoded ram rom tape)))
     (implies (<= (s14-scalar-frame-value-arity (car ins)) (len (cddr ins)))
       (and (consp (nth 2 tx)) (true-listp (nth 2 tx)) (integerp (nth 3 tx)))))
   :hints (("Goal"
     :use ((:instance s14-scalar-frame-decoded-op-with-its-operands-has-an-integer-value
                       (op (caar decoded)) (operands (cddar decoded)) (env (cadr decoded))))
     :in-theory (e/d (acl2::tp-transaction)
                    (acl2::tp-args acl2::tp-read acl2::tp-address acl2::tp-value
                     s14-scalar-frame-value-arity))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scalar-frame-valid-engine-retains-the-literal-decoded-transaction
   (implies (acl2::m5d-engine-valid rom ref)
     (equal (s14-scratch-original-txn rom ref)
            (acl2::tp-transaction (acl2::s14-cold-current-decode ref)
               (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::m5d-engine-valid acl2::m5d-inflight
                   acl2::s14-cold-current-decode s14-scratch-original-txn
                   acl2::nfix-when-natp (:e zp) (:e equal))
                 (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-aligned-running-original-scalar-frame-has-a-typed-literal-transaction
  (let ((tx (s14-scratch-original-txn rom ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (equal tx (acl2::m5d-inflight rom ref))
           (consp (nth 2 tx)) (true-listp (nth 2 tx)) (integerp (nth 3 tx)))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-joint-running-service-reference-decodes-the-current-fitted-coordinate
          s14-scalar-frame-valid-engine-retains-the-literal-decoded-transaction
          (:instance s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-scalar-frame-instruction-table-types-a-listed-instruction
            (pc (nth 2 (m5d-vg-cursor-view prior))) (program *s14-pc-insns*))
          (:instance s14-scalar-frame-literal-decoded-transaction-has-typed-store-data
            (decoded (acl2::s14-cold-current-decode ref))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
         s14-joint-service-agrees m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
         m5d-active-state-p m5d-canonical-running acl2::m5d-engine-valid
         s14-scratch-original-txn acl2::m5d-inflight acl2::nfix-when-natp
         (:e s14-scalar-frame-instruction-table-is-typed) (:e len) (:e zp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess fertilize generalize eliminate-destructors) :do-not-induct t)))
