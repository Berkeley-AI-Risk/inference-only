(in-package "SV")
(include-book "fitted-probability-cutoff"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-mode-known" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; Check the actual write muxes when mass is selected and both inputs are defined.
(defun ts-sampler-store-score-form ()
  (ts-row-pre-contact-term "sampler_store_score"))

(defun ts-sampler-store-mass-form ()
  (ts-row-pre-contact-term "sampler_store_mass"))

(defun ts-sampler-named-row-bits (left index)
  (if (zp left) nil
    (cons (ts-row-pre-contact-term (concatenate 'string "row[" (str::natstr index) "]"))
          (ts-sampler-named-row-bits (1- left) (1+ index)))))

(defun ts-sampler-current-row-form ()
  (ts-row-pack-bits (ts-sampler-named-row-bits 9 0)))

(defun ts-sampler-mass-write-base ()
  (svex-call 'concat (list 5 0 (ts-sampler-current-row-form))))

(defun ts-sampler-write-data-form (plane)
  (svex-rewrite-top (ts-row-pack-bits (ts-row-contact-bits 32 plane "DI" 0))))

(defun ts-sampler-mass-store-selected-p (env)
  (and (equal (svex-eval (ts-sampler-store-score-form) env) 0)
       (equal (svex-eval (ts-sampler-store-mass-form) env) 1)
       (unsigned-byte-p 9 (svex-eval (ts-sampler-current-row-form) env))
       (unsigned-byte-p 31 (svex-eval (ts-probability-observed-mass) env))))

(defun ts-sampler-mass-store-guard ()
  (svex-call 'bitand
             (list (svex-call '=== (list (ts-sampler-store-score-form) 0))
                   (svex-call 'bitand
                              (list (svex-call '=== (list (ts-sampler-store-mass-form) 1))
                                    (svex-call 'bitand
                                               (list (svex-call '=== (list (s14-public-unsigned-check 9 (ts-sampler-current-row-form)) -1))
                                                     (svex-call '=== (list (s14-public-unsigned-check 31 (ts-probability-observed-mass)) -1)))))))))

(defun ts-sampler-store-if-mass (term)
  (svex-call '?* (list (ts-sampler-mass-store-guard) term 0)))

(defun ts-sampler-reference-mass-port (plane kind)
  (case kind
    (:enable 1)
    (:address (ts-sampler-mass-write-base))
    (otherwise (if (eql plane 0) (ts-probability-observed-mass) 0))))

(defun ts-sampler-actual-mass-port (plane kind)
  (case kind
    (:enable (ts-row-port-enable-form plane t))
    (:address (ts-row-port-base-form plane t))
    (otherwise (ts-sampler-write-data-form plane))))

(defthm ts-sampler-no-masks-allow-any-environment
  (svex-env-boolmasks-ok env nil)
  :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp))))

(defun ts-sampler-prove-mass-port (plane kind name state)
  (declare (xargs :mode :program :stobjs state))
  (b* ((lhs (ts-sampler-store-if-mass (ts-sampler-actual-mass-port plane kind)))
       (rhs (ts-sampler-store-if-mass (ts-sampler-reference-mass-port plane kind)))
       (- (cw "Checking mass write plane ~x0 ~x1.~%" plane kind))
       (proof (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs) nil)))
    (value
     `(defthmd ,name
        (equal (svex-eval (ts-sampler-store-if-mass (ts-sampler-actual-mass-port ,plane ,kind)) env)
               (svex-eval (ts-sampler-store-if-mass (ts-sampler-reference-mass-port ,plane ,kind)) env))
        :hints (("Goal"
                 :use ((:instance s14-public-verified-outputs-agree
                                  (lhs (ts-sampler-store-if-mass (ts-sampler-actual-mass-port ,plane ,kind)))
                                  (rhs (ts-sampler-store-if-mass (ts-sampler-reference-mass-port ,plane ,kind)))
                                  (masks nil) (proof ',proof)))
                 :in-theory (union-theories '((:e ts-sampler-store-if-mass)
                                              (:e ts-sampler-actual-mass-port) (:e ts-sampler-reference-mass-port)
                                              (:e s14-public-bit-difference) (:e s14-snapshot-verified-proof)
                                              (:e svar-boolmasks-p) ts-sampler-no-masks-allow-any-environment)
                                            (theory 'minimal-theory))
                 :do-not-induct t))))))

(make-event (ts-sampler-prove-mass-port 0 :enable 'ts-sampler-mass-plane-0-enable state))
(make-event (ts-sampler-prove-mass-port 0 :address 'ts-sampler-mass-plane-0-address state))
(make-event (ts-sampler-prove-mass-port 0 :data 'ts-sampler-mass-plane-0-data state))
(make-event (ts-sampler-prove-mass-port 1 :enable 'ts-sampler-mass-plane-1-enable state))
(make-event (ts-sampler-prove-mass-port 1 :address 'ts-sampler-mass-plane-1-address state))
(make-event (ts-sampler-prove-mass-port 1 :data 'ts-sampler-mass-plane-1-data state))

(defthmd ts-sampler-first-bit-of-packed-word
  (equal (4vec-part-select 0 1 (4vec-concat 1 low high))
         (4vec-concat 1 low 0))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                    2vec-p 2vec->val))))

(defthmd ts-sampler-bit-above-first-of-packed-word
  (implies (posp off)
           (equal (4vec-part-select off 1 (4vec-concat 1 low high))
                  (4vec-part-select (1- off) 1 high)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split
                                   bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-sampler-packed-svex-bit-is-the-addressed-term
  (implies (and (natp off) (< off (len bits)))
           (equal (4vec-part-select off 1 (svex-eval (ts-row-pack-bits bits) env))
                  (4vec-concat 1 (svex-eval (nth off bits) env) 0)))
  :hints (("Goal" :induct (nth off bits)
           :in-theory (e/d (ts-row-pack-bits ts-row-eval-concat-one-lane
                            ts-sampler-first-bit-of-packed-word ts-sampler-bit-above-first-of-packed-word)
                           (svex-eval-of-svex-call svex-eval-when-fncall svex-eval 4vec-concat 4vec-part-select)))))

(defthmd ts-sampler-row-contact-count
  (equal (len (ts-row-contact-bits n plane port index)) (nfix n))
  :hints (("Goal" :induct (ts-row-contact-bits n plane port index)
           :in-theory (e/d (ts-row-contact-bits) (ts-row-contact-name ts-row-pre-contact-term)))))

(defthmd ts-sampler-row-base-numerical-value
  (implies (unsigned-byte-p 9 row)
           (equal (4vec-concat 5 0 row) (* 32 row)))
  :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p logapp ash unsigned-byte-p))))

(defthmd ts-sampler-unsigned-guard-comparisons-are-known
  (implies (and (natp width) (unsigned-byte-p width word))
           (and (equal (4vec-< word 0) 0)
                (equal (4vec-< word (expt 2 width)) -1)))
  :hints (("Goal" :in-theory (enable 4vec-< 4vec-p 2vec-p 2vec->val bool->vec
                                     unsigned-byte-p integer-range-p))))

(defthmd ts-sampler-numerical-word-satisfies-its-svex-width-guard
  (implies (and (natp width) (unsigned-byte-p width (svex-eval form env)))
           (equal (svex-eval (s14-public-unsigned-check width form) env) -1))
  :hints (("Goal" :use ((:instance ts-sampler-unsigned-guard-comparisons-are-known
                                   (word (svex-eval form env))))
           :in-theory (e/d (s14-public-unsigned-check svex-eval svexlist-eval svex-apply 4vec-bitand 4vec-bitnot)
                            (4vec-<))
           :do-not-induct t)))

(defthmd ts-sampler-guard-from-defined-address-and-mass
  (implies (and (equal (svex-eval score env) 0) (equal (svex-eval mass env) 1)
                (unsigned-byte-p 9 (svex-eval row env)) (unsigned-byte-p 31 (svex-eval payload env)))
           (equal (svex-eval
                   (svex-call 'bitand
                    (list (svex-call '=== (list score 0))
                          (svex-call 'bitand
                           (list (svex-call '=== (list mass 1))
                                 (svex-call 'bitand
                                  (list (svex-call '=== (list (s14-public-unsigned-check 9 row) -1))
                                        (svex-call '=== (list (s14-public-unsigned-check 31 payload) -1))))))))
                   env)
                  -1))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                   (width 9) (form row))
                         (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                    (width 31) (form payload)))
           :in-theory (e/d (svex-eval svexlist-eval svex-apply 4vec-=== 4vec-bitand)
                            (s14-public-unsigned-check))
           :do-not-induct t)))

(defthmd ts-sampler-select-p-makes-the-observed-mass-guard-true
  (implies (ts-sampler-mass-store-selected-p env)
           (equal (svex-eval (ts-sampler-mass-store-guard) env) -1))
  :hints (("Goal" :use ((:instance ts-sampler-guard-from-defined-address-and-mass
                                   (score (ts-sampler-store-score-form)) (mass (ts-sampler-store-mass-form))
                                   (row (ts-sampler-current-row-form)) (payload (ts-probability-observed-mass))))
           :in-theory (union-theories '(ts-sampler-mass-store-selected-p ts-sampler-mass-store-guard)
                                      (theory 'minimal-theory)))))

(defthmd ts-sampler-svex-true-guard-selects-the-expression
  (implies (equal (svex-eval guard env) -1)
           (equal (svex-eval (svex-call '?* (list guard form 0)) env) (svex-eval form env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-?* 3vec-?*))))

(defthmd ts-sampler-guarded-term-denotes-selected-expression
  (implies (ts-sampler-mass-store-selected-p env)
           (equal (svex-eval (ts-sampler-store-if-mass form) env) (svex-eval form env)))
  :hints (("Goal" :use (ts-sampler-select-p-makes-the-observed-mass-guard-true
                        (:instance ts-sampler-svex-true-guard-selects-the-expression
                                   (guard (ts-sampler-mass-store-guard))))
           :in-theory (union-theories '(ts-sampler-store-if-mass) (theory 'minimal-theory)))))

(defthmd ts-sampler-mass-port-guarded-binding
  (implies (and (member-equal plane '(0 1)) (member-equal kind '(:enable :address :data)))
           (equal (svex-eval (ts-sampler-store-if-mass (ts-sampler-actual-mass-port plane kind)) env)
                  (svex-eval (ts-sampler-store-if-mass (ts-sampler-reference-mass-port plane kind)) env)))
  :hints (("Goal" :use (ts-sampler-mass-plane-0-enable ts-sampler-mass-plane-0-address ts-sampler-mass-plane-0-data ts-sampler-mass-plane-1-enable ts-sampler-mass-plane-1-address ts-sampler-mass-plane-1-data)
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-selected-mass-port-equals-its-reference
  (implies (and (member-equal plane '(0 1)) (member-equal kind '(:enable :address :data))
                (ts-sampler-mass-store-selected-p env))
           (equal (svex-eval (ts-sampler-actual-mass-port plane kind) env)
                  (svex-eval (ts-sampler-reference-mass-port plane kind) env)))
  :hints (("Goal" :use (ts-sampler-mass-port-guarded-binding
                        (:instance ts-sampler-guarded-term-denotes-selected-expression
                                   (form (ts-sampler-actual-mass-port plane kind)))
                        (:instance ts-sampler-guarded-term-denotes-selected-expression
                                   (form (ts-sampler-reference-mass-port plane kind))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-row-base-form-is-the-numerical-address
  (implies (and (unsigned-byte-p 9 row)
                (equal (svex-eval (ts-sampler-current-row-form) env) row))
           (equal (svex-eval (ts-sampler-mass-write-base) env) (* 32 row)))
  :hints (("Goal" :use (ts-sampler-row-base-numerical-value
                        (:instance ts-row-eval-constant-width-concat
                                   (width 5) (low 0) (high (ts-sampler-current-row-form))))
           :in-theory (union-theories '(ts-sampler-mass-write-base ts-row-eval-of-integer (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-selected-mass-store-uses-both-physical-ports
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                (equal (svex-eval (ts-sampler-current-row-form) env) row)
                (ts-sampler-mass-store-selected-p env))
           (and (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))
                (equal (svex-eval (ts-sampler-write-data-form plane) env)
                       (if (eql plane 0) (svex-eval (ts-probability-observed-mass) env) 0))))
  :hints (("Goal" :use (ts-sampler-row-base-form-is-the-numerical-address
                        (:instance ts-sampler-selected-mass-port-equals-its-reference (kind :enable))
                        (:instance ts-sampler-selected-mass-port-equals-its-reference (kind :address))
                        (:instance ts-sampler-selected-mass-port-equals-its-reference (kind :data)))
           :in-theory (union-theories '(ts-sampler-actual-mass-port ts-sampler-reference-mass-port
                                        ts-row-eval-of-integer (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-written-word-provides-the-data-port-lane
  (implies (unsigned-byte-p 5 off)
           (equal (4vec-part-select off 1 (svex-eval (ts-sampler-write-data-form plane) env))
                  (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) env) 0)))
  :hints (("Goal" :use ((:instance ts-sampler-packed-svex-bit-is-the-addressed-term
                                   (bits (ts-row-contact-bits 32 plane "DI" 0))))
           :in-theory (e/d (ts-sampler-write-data-form svex-rewrite-top-correct ts-sampler-row-contact-count
                            unsigned-byte-p integer-range-p)
                           (svex-eval 4vec-part-select 4vec-concat ts-row-contact-bits
                            ts-row-pack-bits nth))
           :do-not '(preprocess) :do-not-induct t)))

; Bind the logical row and the cumulative scan's input to the physical read ports.
(defun ts-sampler-row-bit-plane (bit)
  (if (< (nfix bit) 32) 0 1))

(defun ts-sampler-row-bit-offset (bit)
  (if (< (nfix bit) 32) (nfix bit) (- (nfix bit) 32)))

(defun ts-sampler-cumulative-data-bit (bit)
  (ts-row-pre-contact-term (concatenate 'string "sampler_row_data[" (str::natstr bit) "]")))

(defun ts-sampler-scan-read-route-matches-p (width)
  (if (zp width) t
    (let* ((bit (1- width))
           (plane (ts-sampler-row-bit-plane bit))
           (off (ts-sampler-row-bit-offset bit)))
      (and (equal (ts-sampler-cumulative-data-bit bit) (ts-row-do-pin plane off))
           (ts-sampler-scan-read-route-matches-p bit)))))

(assert-event (ts-sampler-scan-read-route-matches-p 40))

(defthmd ts-sampler-scan-read-route-count-implies-bit-match
  (implies (and (natp n) (natp bit) (< bit n) (ts-sampler-scan-read-route-matches-p n))
           (equal (ts-sampler-cumulative-data-bit bit)
                  (ts-row-do-pin (ts-sampler-row-bit-plane bit) (ts-sampler-row-bit-offset bit))))
  :hints (("Goal" :induct (ts-sampler-scan-read-route-matches-p n)
           :in-theory (e/d (ts-sampler-scan-read-route-matches-p)
                           (ts-sampler-cumulative-data-bit ts-row-do-pin
                            ts-sampler-row-bit-plane ts-sampler-row-bit-offset)))))

(defthmd ts-sampler-cumulative-bus-bit-is-the-fitted-ram-output
  (implies (and (natp bit) (< bit 40))
           (equal (ts-sampler-cumulative-data-bit bit)
                  (ts-row-do-pin (ts-sampler-row-bit-plane bit)
                                 (ts-sampler-row-bit-offset bit))))
  :hints (("Goal" :use ((:instance ts-sampler-scan-read-route-count-implies-bit-match (n 40)))
           :in-theory (union-theories '((:e ts-sampler-scan-read-route-matches-p) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-sampler-visible-row-bit-is-in-the-selected-bank
  (implies (and (natp bit) (< bit 40))
           (and (member-equal (ts-sampler-row-bit-plane bit) '(0 1))
                (unsigned-byte-p 5 (ts-sampler-row-bit-offset bit))))
  :hints (("Goal" :in-theory (enable ts-sampler-row-bit-plane ts-sampler-row-bit-offset
                                     unsigned-byte-p integer-range-p))))

(defthmd ts-sampler-read-address-term-uses-the-current-row
  (implies (member-equal plane '(0 1))
           (equal (svex-rewrite-top (ts-row-port-base-form plane nil))
                  (svex-rewrite-top (ts-sampler-mass-write-base))))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-row-port-base-form)
                                        (:e ts-sampler-mass-write-base) (:e svex-rewrite-top)
                                        (:e consp) (:e car) (:e cdr) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-current-row-is-the-fitted-read-address
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                (equal (svex-eval (ts-sampler-current-row-form) env) row))
           (equal (svex-eval (ts-row-port-base-form plane nil) env) (* 32 row)))
  :hints (("Goal" :use (ts-sampler-read-address-term-uses-the-current-row
                        ts-sampler-row-base-form-is-the-numerical-address
                        (:instance svex-rewrite-top-correct (x (ts-row-port-base-form plane nil)))
                        (:instance svex-rewrite-top-correct (x (ts-sampler-mass-write-base))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
