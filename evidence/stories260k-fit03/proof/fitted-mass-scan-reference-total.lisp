(in-package "SV")
(include-book "fitted-mass-scan-reference-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Bind the fitted total register, including initialization, hold, and sum.

(defun ts-mass-scan-total-form ()
  (s14-public-limit-term 40 (svex-var (s14-public-register-key '("sampler" . "total")))))

(defun ts-mass-scan-next-total-form ()
  (s14-public-limit-term 40 (ts-row-fitted-state-form '("sampler" . "total"))))

(defthmd ts-mass-scan-total-is-not-a-static-input
  (not (svex-env-boundp (s14-public-register-key '("sampler" . "total")) (caddr (ts-machine-tables))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e s14-public-register-key)
                                             (:e svex-env-boundp) (:e car) (:e cdr))
                                           (theory 'minimal-theory)))))

(defthmd ts-mass-scan-total-observed-after-the-edge
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-mass-scan-total-form)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
                  (svex-eval (ts-mass-scan-next-total-form) (ts-row-edge-env rst rx prior))))
  :hints (("Goal"
           :use (ts-mass-scan-total-is-not-a-static-input
                 (:instance ts-row-state-form-denotes-actual-observed-clock (name '("sampler" . "total"))))
           :in-theory (union-theories '(ts-mass-scan-total-form ts-mass-scan-next-total-form s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer (:e natp) (:e integerp)
                                        ts-probability-variable-is-its-environment-binding
                                        ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append (:e s14-public-register-key)
                                        ts-row-state-after car-cons cdr-cons mv-nth (:e mv-nth)
                                        (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(ts-control-check 1 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-mass-scan-score-read-holds-total)
(ts-control-check 2 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-mass-scan-gap-holds-total)
(ts-control-check 3 t (ts-mass-scan-next-total-form) (ts-mass-scan-total-form) ts-mass-scan-lookup-holds-total)

(defun ts-mass-scan-final-score-next-total ()
  (svex-call '?* (list (ts-mass-scan-final-score-test) (ts-mass-scan-next-total-form) 0)))

(ts-control-check 0 nil (ts-mass-scan-final-score-next-total) 0 ts-mass-scan-final-score-clears-total)

(defun ts-mass-scan-defined-total-mass-guard ()
  (svex-call 'bitand
             (list (ts-head-clock-sized 40 (ts-mass-scan-total-form))
                   (ts-head-clock-sized 31 (ts-probability-observed-mass)))))

(defun ts-mass-scan-when-total-and-mass-defined (form)
  (svex-call '?* (list (ts-mass-scan-defined-total-mass-guard) form 0)))

(defun ts-mass-scan-reference-add-mass ()
  (s14-public-limit-term 40 (svex-call '+ (list (ts-mass-scan-total-form) (ts-probability-observed-mass)))))

(defun ts-mass-scan-guarded-actual-mass-addition ()
  (ts-mass-scan-when-total-and-mass-defined (ts-mass-scan-next-total-form)))

(defun ts-mass-scan-guarded-reference-mass-addition ()
  (ts-mass-scan-when-total-and-mass-defined (ts-mass-scan-reference-add-mass)))

(ts-control-check 4 t (ts-mass-scan-guarded-actual-mass-addition) (ts-mass-scan-guarded-reference-mass-addition)
                  ts-mass-scan-sum-adds-the-defined-mass)

; Interpret the fitted sum as the low 40 bits of the numerical addition.

(defthmd ts-mass-scan-final-score-sets-next-total-to-zero
  (implies (and (ts-control-live-phase-p 0 nil env)
                (equal (svex-eval (ts-sampler-store-score-form) env) 1)
                (equal (svex-eval (ts-head-score-index-form) env) 511))
           (equal (svex-eval (ts-mass-scan-next-total-form) env) 0))
  :hints (("Goal"
           :use (ts-mass-scan-final-score-clears-total
                 (:instance ts-head-clock-eval-constant-test (form (ts-sampler-store-score-form)) (n 1))
                 (:instance ts-head-clock-eval-constant-test (form (ts-head-score-index-form)) (n 511))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (ts-mass-scan-final-score-test)) (form (ts-mass-scan-next-total-form))))
           :in-theory (union-theories '(ts-mass-scan-final-score-test ts-mass-scan-final-score-next-total
                                        ts-head-clock-eval-boolean-and ts-row-eval-of-integer
                                        (:e member-equal) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-defined-total-and-mass-select-the-term
  (implies (and (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) env))
                (unsigned-byte-p 31 (svex-eval (ts-probability-observed-mass) env)))
           (equal (svex-eval (ts-mass-scan-when-total-and-mass-defined form) env)
                  (svex-eval form env)))
  :hints (("Goal"
           :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 40) (form (ts-mass-scan-total-form)))
                 (:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                            (width 31) (form (ts-probability-observed-mass)))
                 (:instance ts-head-clock-eval-constant-test
                            (form (s14-public-unsigned-check 40 (ts-mass-scan-total-form))) (n -1))
                 (:instance ts-head-clock-eval-constant-test
                            (form (s14-public-unsigned-check 31 (ts-probability-observed-mass))) (n -1))
                 (:instance ts-sampler-svex-true-guard-selects-the-expression
                            (guard (ts-mass-scan-defined-total-mass-guard))))
           :in-theory (union-theories '(ts-mass-scan-when-total-and-mass-defined ts-mass-scan-defined-total-mass-guard
                                        ts-head-clock-sized ts-head-clock-eval-boolean-and
                                        (:e member-equal) (:e natp) (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-fitted-binary-addition-on-known-operands
  (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
           (equal (svex-eval (svex-call '+ (list a b)) env)
                  (+ (svex-eval a env) (svex-eval b env))))
  :hints (("Goal"
           :in-theory (union-theories '(svex-eval-of-svex-call svexlist-eval svex-apply
                                        4vec-plus 4vec-p-when-integerp 2vec-p 2vec->val 2vec 4vec ifix acl2::lifix
                                        4vec->upper 4vec->lower
                                        4veclist-fix 4veclist-nth-safe-of-cons 4vec-fix
                                        car-cons cdr-cons (:e consp) (:e fnsym-fix) (:e zp)
                                        (:e binary-+) (:e eq) (:e eql) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-reference-addition-is-the-numerical-sum
  (let ((total (svex-eval (ts-mass-scan-total-form) env))
        (mass (svex-eval (ts-probability-observed-mass) env)))
    (implies (and (integerp total) (integerp mass))
             (equal (svex-eval (ts-mass-scan-reference-add-mass) env)
                    (loghead 40 (+ total mass)))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-fitted-binary-addition-on-known-operands
                            (a (ts-mass-scan-total-form)) (b (ts-probability-observed-mass)))
                 (:instance ts-row-eval-constant-width-concat (width 40)
                            (low (svex-call '+ (list (ts-mass-scan-total-form) (ts-probability-observed-mass))))
                            (high 0)))
           :in-theory (union-theories '(ts-mass-scan-reference-add-mass s14-public-limit-term
                                        ts-row-eval-of-integer
                                        (:e natp) (:e integerp) (:e equal)
                                        2vec-p 2vec->val 2vec 4vec-concat 4vec-p 4vec->upper 4vec->lower 4vec
                                        ifix acl2::lifix bitops::logapp-of-j-0 (:type-prescription acl2::loghead-type))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-sum-phase-updates-the-total-to-the-numerical-sum
  (let ((total (svex-eval (ts-mass-scan-total-form) env))
        (mass (svex-eval (ts-probability-observed-mass) env)))
    (implies (and (ts-control-live-phase-p 4 t env)
                  (unsigned-byte-p 40 total) (unsigned-byte-p 31 mass))
             (equal (svex-eval (ts-mass-scan-next-total-form) env)
                    (loghead 40 (+ total mass)))))
  :hints (("Goal"
           :use (ts-mass-scan-sum-adds-the-defined-mass ts-mass-scan-reference-addition-is-the-numerical-sum
                 (:instance ts-mass-scan-defined-total-and-mass-select-the-term (form (ts-mass-scan-next-total-form)))
                 (:instance ts-mass-scan-defined-total-and-mass-select-the-term (form (ts-mass-scan-reference-add-mass))))
           :in-theory (union-theories '(ts-mass-scan-guarded-actual-mass-addition
                                        ts-mass-scan-guarded-reference-mass-addition
                                        unsigned-byte-p integer-range-p (:e integerp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the mass supplied to the total register on the same clock.

(defthmd ts-mass-scan-mass-register-contains-the-reference-value
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (clock (+ 3 (* 4 row)))
         (store (ts-head-arithmetic-slot-env clock mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (mass (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores)
                             (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom)))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (unsigned-byte-p 9 row) (< clock (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (and (unsigned-byte-p 31 mass)
                  (equal (svex-eval (ts-probability-observed-mass) store) mass))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-each-fitted-mass-write-agrees-with-the-reference-sampler (plane 0))
                 (:instance ts-sampler-selected-mass-port-equals-its-reference
                            (plane 0) (kind :data)
                            (env (ts-head-arithmetic-slot-env (+ 3 (* 4 row)) mass-pins
                                    (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-sampler-mass-store-selected-p
                                        ts-sampler-actual-mass-port ts-sampler-reference-mass-port
                                        member-equal (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Define and bound each prefix of the executable reference masses.

(defthmd ts-mass-scan-fixed-exponential-mass-is-bounded
  (let ((mass (acl2::ts-mass best score (exp-words))))
    (and (natp mass) (unsigned-byte-p 31 mass) (<= mass 1073741824)))
  :hints (("Goal"
           :use ((:instance s14-exp-legal-model-word (i (ash (nfix (- (ifix best) (ifix score))) -8))))
           :in-theory (union-theories '(acl2::ts-mass unsigned-byte-p integer-range-p natp posp
                                        (:type-prescription bitops::ash-natp-type) (:type-prescription nfix)
                                        acl2::nfix-when-natp (:e equal) (:e natp) (:e integerp) (:e expt)
                                        (:e <) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-mass-scan-reference-prefix-total (rows scores)
  (if (zp rows) 0
    (let ((row (1- rows)))
      (+ (ts-mass-scan-reference-prefix-total row scores)
         (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words))))))

(defthmd ts-mass-scan-reference-prefix-total-step
  (implies (natp row)
           (equal (ts-mass-scan-reference-prefix-total (1+ row) scores)
                  (+ (ts-mass-scan-reference-prefix-total row scores)
                     (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words)))))
  :hints (("Goal" :expand ((ts-mass-scan-reference-prefix-total (1+ row) scores))
           :in-theory (union-theories '(natp zp fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e zp) (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-reference-prefix-total-is-bounded
  (implies (natp rows)
           (and (natp (ts-mass-scan-reference-prefix-total rows scores))
                (<= (ts-mass-scan-reference-prefix-total rows scores) (* 1073741824 rows))))
  :hints (("Goal" :induct (ts-mass-scan-reference-prefix-total rows scores)
           :in-theory (union-theories '((:induction ts-mass-scan-reference-prefix-total)
                                        natp zp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :expand ((ts-mass-scan-reference-prefix-total rows scores))
           :use ((:instance ts-mass-scan-fixed-exponential-mass-is-bounded
                            (best (acl2::ts-maximum scores)) (score (nth (1- rows) scores))))
           :in-theory (union-theories '(natp zp (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e binary-*))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((ts-mass-scan-reference-prefix-total rows scores)))))

(defthmd ts-mass-scan-no-reference-prefix-overflows-the-total-register
  (implies (and (natp rows) (<= rows 512))
           (unsigned-byte-p 40 (ts-mass-scan-reference-prefix-total rows scores)))
  :hints (("Goal"
           :use ts-mass-scan-reference-prefix-total-is-bounded
           :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-specification-masses-have-the-score-vector-length
  (equal (len (acl2::ts-masses scores best table)) (len scores))
  :hints (("Goal" :induct (acl2::ts-masses scores best table)
           :expand ((acl2::ts-masses scores best table))
           :in-theory (union-theories '((:induction acl2::ts-masses) len endp car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-each-specification-mass-comes-from-its-indexed-score
  (implies (and (natp i) (< i (len scores)))
           (equal (nth i (acl2::ts-masses scores best table))
                  (acl2::ts-mass best (nth i scores) table)))
  :hints (("Goal" :induct (nth i scores)
           :expand ((acl2::ts-masses scores best table))
           :in-theory (union-theories '((:induction nth) nth natp zp len endp car-cons cdr-cons
                                        (:e consp) (:e natp) (:e integerp) (:e zp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-mass-scan-specification-total-of-append
  (equal (acl2::ts-total (append left right))
         (+ (acl2::ts-total left) (acl2::ts-total right)))
  :hints (("Goal" :induct (acl2::ts-total left)
           :in-theory (union-theories '((:induction acl2::ts-total) acl2::ts-total binary-append endp
                                        car-cons cdr-cons associativity-of-+ fix-of-number unicity-of-0
                                        (:type-prescription acl2::ts-total) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))))

(defthmd ts-mass-scan-specification-total-of-one-mass
  (equal (acl2::ts-total (list mass)) (nfix mass))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::ts-total endp car-cons cdr-cons fix-of-number unicity-of-0
                                        (:e consp) (:e equal) (:e integerp) (:type-prescription nfix))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-prefix-total-adds-the-next-reference-mass
  (let* ((best (acl2::ts-maximum scores))
         (masses (acl2::ts-masses scores best (exp-words)))
         (mass (acl2::ts-mass best (nth row scores) (exp-words))))
    (implies (and (natp row) (< row (len scores)))
             (equal (acl2::ts-total (take (1+ row) masses))
                    (+ (acl2::ts-total (take row masses)) mass))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-specification-masses-have-the-score-vector-length
                            (best (acl2::ts-maximum scores)) (table (exp-words)))
                 (:instance ts-mass-scan-each-specification-mass-comes-from-its-indexed-score
                            (i row) (best (acl2::ts-maximum scores)) (table (exp-words)))
                 (:instance ts-mass-scan-fixed-exponential-mass-is-bounded
                            (best (acl2::ts-maximum scores)) (score (nth row scores)))
                 (:instance ts-head-logit-take-successor-splits-off-one-sample
                            (n row) (pins (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words))))
                 (:instance ts-mass-scan-specification-total-of-append
                            (left (take row (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words))))
                            (right (list (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words))))))
           :in-theory (union-theories '(ts-mass-scan-specification-total-of-one-mass acl2::nfix-when-natp
                                        (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Identify the completed prefix with the sampler total and rule out overflow.

(defthmd ts-mass-scan-reference-prefix-total-is-the-specification-prefix-total
  (implies (and (natp rows) (<= rows (len scores)))
           (equal (ts-mass-scan-reference-prefix-total rows scores)
                  (acl2::ts-total (take rows (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words))))))
  :hints (("Goal" :induct (ts-mass-scan-reference-prefix-total rows scores)
           :in-theory (union-theories '((:induction ts-mass-scan-reference-prefix-total)
                                        natp zp (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-mass-scan-reference-prefix-total-step (row (1- rows)))
                 (:instance ts-mass-scan-prefix-total-adds-the-next-reference-mass (row (1- rows))))
           :in-theory (union-theories '(natp zp fix-of-number unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((ts-mass-scan-reference-prefix-total rows scores))
           :in-theory (union-theories '(natp zp acl2::take-of-zero acl2::ts-total
                                        (:e endp) (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-take-all-reference-masses-is-the-complete-list
  (let ((masses (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words))))
    (implies (equal (len scores) 512)
             (equal (take 512 masses) masses)))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-specification-masses-have-the-score-vector-length
                            (best (acl2::ts-maximum scores)) (table (exp-words)))
                 (:instance acl2::take-of-len-free
                            (acl2::len 512) (acl2::x (acl2::ts-masses scores (acl2::ts-maximum scores) (exp-words)))))
           :in-theory (union-theories '((:type-prescription acl2::ts-masses)
                                        acl2::list-fix-when-true-listp (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-full-reference-prefix-total-is-the-sampler-total
  (let* ((scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (equal (ts-mass-scan-reference-prefix-total 512 scores)
           (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))
  :hints (("Goal"
           :use (ts-head-maximum-reference-score-vector-length ts-mass-scan-table-is-the-fixed-reference-exponential
                 (:instance ts-mass-scan-reference-prefix-total-is-the-specification-prefix-total
                            (rows 512) (scores (ts-head-maximum-reference-score-vector pos ram tape)))
                 (:instance ts-mass-scan-take-all-reference-masses-is-the-complete-list
                            (scores (ts-head-maximum-reference-score-vector pos ram tape))))
           :in-theory (union-theories '((:e natp) (:e equal) (:e <)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-reference-prefix-steps-without-wrap
  (implies (and (natp row) (< row 512))
           (equal (loghead 40 (+ (ts-mass-scan-reference-prefix-total row scores)
                                 (acl2::ts-mass (acl2::ts-maximum scores) (nth row scores) (exp-words))))
                  (ts-mass-scan-reference-prefix-total (1+ row) scores)))
  :hints (("Goal"
           :use (ts-mass-scan-reference-prefix-total-step
                 (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register (rows (1+ row)))
                 (:instance acl2::loghead-identity
                            (acl2::size 40) (acl2::i (ts-mass-scan-reference-prefix-total (1+ row) scores))))
           :in-theory (union-theories '(natp (:e natp) (:e integerp) (:e equal) (:e <)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Derive initialization and each fitted step from the indexed scan.

(defthmd ts-mass-scan-head-handoff-clears-the-fitted-total
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0))
             (equal (svex-eval (ts-mass-scan-total-form) (ts-row-edge-env next-rst next-rx entry)) 0)))
  :hints (("Goal"
           :use ((:instance ts-head-maximum-qualified-scan-starts-at-the-first-mac (pins head-pins))
                 (:instance ts-head-maximum-indexed-head-clock-is-live (n 262143) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-maximum-sampler-is-idle-until-the-last-head-edge (n 262143) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 262143) (pins head-pins)
                            (prior (ts-row-replay clears frame)))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth 262143 head-pins))
                            (prior (ts-head-arithmetic-slot-state 262143 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-clock-strobe-position-is-the-last-edge-of-its-score-row
                            (rst (car (nth 262143 head-pins))) (rx (cadr (nth 262143 head-pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-final-score-sets-next-total-to-zero
                            (env (ts-head-arithmetic-slot-env 262143 head-pins (ts-row-replay clears frame))))
                 (:instance ts-mass-scan-total-observed-after-the-edge
                            (rst (car (nth 262143 head-pins))) (rx (cadr (nth 262143 head-pins)))
                            (prior (ts-head-arithmetic-slot-state 262143 head-pins (ts-row-replay clears frame)))))
           :in-theory (union-theories '(ts-head-maximum-qualified-scan-p ts-head-arithmetic-slot-env
                                        ts-head-clock-field ts-control-live-phase-p
                                        (:e natp) (:e equal) (:e <) (:e binary-+) (:e loghead) (:e logtail))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-total-steps-on-a-live-phase
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (old (svex-eval (ts-mass-scan-total-form) before))
         (mass (svex-eval (ts-probability-observed-mass) before)))
    (implies (and (bitp rst) (bitp rx) (member-equal phase '(1 2 3 4))
                  (ts-control-live-phase-p phase t before)
                  (implies (equal phase 4) (and (unsigned-byte-p 40 old) (unsigned-byte-p 31 mass))))
             (equal (svex-eval (ts-mass-scan-total-form) after)
                    (if (equal phase 4) (loghead 40 (+ old mass)) old))))
  :hints (("Goal"
           :cases ((equal phase 1) (equal phase 2) (equal phase 3) (equal phase 4))
           :use (ts-mass-scan-total-observed-after-the-edge
                 (:instance ts-mass-scan-score-read-holds-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-gap-holds-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-lookup-holds-total (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-mass-scan-sum-phase-updates-the-total-to-the-numerical-sum (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(member-equal car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-mass-scan-completed-row-count-is-clock-indexed
  (implies (unsigned-byte-p 11 n)
           (let ((row (logtail 2 n))
                 (phase (ts-mass-scan-phase-at n)))
             (and (unsigned-byte-p 9 row)
                  (member-equal phase '(1 2 3 4))
                  (implies (equal phase 4) (equal (+ 3 (* 4 row)) n))
                  (equal (logtail 2 (1+ n))
                         (if (equal phase 4) (1+ row) row)))))
  :rule-classes nil
  :hints (("Goal" :in-theory (enable ts-mass-scan-phase-at))))

(defthmd ts-mass-scan-indexed-accumulator-recurrence
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (current (ts-head-arithmetic-slot-env n mass-pins entry))
         (next (ts-head-arithmetic-slot-env (1+ n) mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (rows (logtail 2 n))
         (mass (acl2::ts-mass (acl2::ts-maximum scores) (nth rows scores) (exp-words))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (unsigned-byte-p 11 n) (< n (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) current)))
             (equal (svex-eval (ts-mass-scan-total-form) next)
                    (if (equal (ts-mass-scan-phase-at n) 4)
                        (loghead 40 (+ (svex-eval (ts-mass-scan-total-form) current) mass))
                      (svex-eval (ts-mass-scan-total-form) current)))))
  :hints (("Goal"
           :cases ((equal (ts-mass-scan-phase-at n) 4))
           :use (ts-mass-scan-completed-row-count-is-clock-indexed
                 ts-mass-scan-every-contact-follows-the-same-qualified-head
                 ts-mass-scan-table-is-the-fixed-reference-exponential
                 (:instance ts-mass-scan-mass-register-contains-the-reference-value (row (logtail 2 n)))
                 (:instance ts-mass-scan-indexed-edge-has-live-pins (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits (pins (nth n mass-pins))
                            (prior (ts-head-arithmetic-slot-state n mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
                 (:instance ts-mass-scan-total-steps-on-a-live-phase
                            (phase (ts-mass-scan-phase-at n))
                            (rst (car (nth n mass-pins))) (rx (cadr (nth n mass-pins)))
                            (next-rst (car (nth (1+ n) mass-pins))) (next-rx (cadr (nth (1+ n) mass-pins)))
                            (prior (ts-head-arithmetic-slot-state n mass-pins
                                      (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame))))))
           :in-theory (union-theories '(ts-mass-scan-contacts-at ts-head-arithmetic-slot-env ts-control-live-phase-p
                                        unsigned-byte-p integer-range-p natp (:e natp) (:e integerp)
                                        (:e equal) (:e expt) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Induct over the scan clocks through the first draw phase.

(defthmd ts-mass-scan-reference-total-prefix-follows-one-clock
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (current (ts-head-arithmetic-slot-env n mass-pins entry))
         (next (ts-head-arithmetic-slot-env (1+ n) mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (unsigned-byte-p 11 n) (< n (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0)
                  (equal (svex-eval (ts-mass-scan-total-form) current)
                         (ts-mass-scan-reference-prefix-total (logtail 2 n) scores)))
             (equal (svex-eval (ts-mass-scan-total-form) next)
                    (ts-mass-scan-reference-prefix-total (logtail 2 (1+ n)) scores))))
  :hints (("Goal"
           :cases ((equal (ts-mass-scan-phase-at n) 4))
           :use (ts-mass-scan-indexed-accumulator-recurrence ts-mass-scan-completed-row-count-is-clock-indexed
                 (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register
                            (rows (logtail 2 n)) (scores (ts-head-maximum-reference-score-vector pos ram tape)))
                 (:instance ts-mass-scan-reference-prefix-steps-without-wrap
                            (row (logtail 2 n)) (scores (ts-head-maximum-reference-score-vector pos ram tape))))
           :in-theory (union-theories '(natp unsigned-byte-p integer-range-p
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-total-register-matches-all-completed-reference-masses
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (env (ts-head-arithmetic-slot-env n mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape)))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (natp n) (<= n 2048) (<= n (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (equal (svex-eval (ts-mass-scan-total-form) env)
                    (ts-mass-scan-reference-prefix-total (logtail 2 n) scores))))
  :hints (("Goal" :induct (ts-head-arithmetic-slot-state
                           n mass-pins (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))
           :in-theory (union-theories '((:induction ts-head-arithmetic-slot-state) natp zp
                                        (:e natp) (:e integerp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use ((:instance ts-mass-scan-reference-total-prefix-follows-one-clock (n (1- n))))
           :in-theory (union-theories '(zp natp unsigned-byte-p integer-range-p fix-of-number
                                        unicity-of-0 acl2::fold-consts-in-+
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use ((:instance ts-mass-scan-head-handoff-clears-the-fitted-total
                            (next-rst (caar mass-pins)) (next-rx (cadar mass-pins))))
           :expand ((ts-mass-scan-reference-prefix-total 0 (ts-head-maximum-reference-score-vector pos ram tape)))
           :in-theory (union-theories '(zp natp ts-head-arithmetic-slot-env ts-head-logit-nth-zero-is-car
                                        ts-head-logit-zero-clock-slot-state
                                        (:e natp) (:e integerp) (:e equal) (:e <) (:e logtail))
                                      (theory 'minimal-theory)))))

(defthmd ts-mass-scan-fitted-draw-starts-with-the-complete-reference-total
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (env (ts-head-arithmetic-slot-env 2048 mass-pins entry))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (and (equal (svex-eval (ts-control-phase-form) env) 5)
                  (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) env))
                  (equal (svex-eval (ts-mass-scan-total-form) env)
                         (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-total-register-matches-all-completed-reference-masses (n 2048))
                 (:instance ts-mass-scan-every-contact-follows-the-same-qualified-head (n 2048))
                 (:instance ts-mass-scan-no-reference-prefix-overflows-the-total-register
                            (rows 512) (scores (ts-head-maximum-reference-score-vector pos ram tape)))
                 ts-mass-scan-full-reference-prefix-total-is-the-sampler-total)
           :in-theory (union-theories '(ts-mass-scan-contacts-at
                                        (:e ts-mass-scan-phase-at) (:e logtail) (:e natp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Observe the clocked handoff for arbitrary next reset and serial samples.

(defthmd ts-mass-scan-draw-entry-registers-are-independent-of-next-pins
  (let* ((after (ts-head-arithmetic-slot-state 2048 pins prior))
         (indexed (ts-head-arithmetic-slot-env 2048 pins prior))
         (actual (ts-row-edge-env next-rst next-rx after)))
    (implies (and (<= 2048 (len pins)) (ts-head-clock-uncanceled-window-p pins prior 0))
             (and (equal (svex-eval (ts-control-phase-form) actual) (svex-eval (ts-control-phase-form) indexed))
                  (equal (svex-eval (ts-mass-scan-total-form) actual) (svex-eval (ts-mass-scan-total-form) indexed)))))
  :hints (("Goal"
           :use ((:instance ts-mass-scan-indexed-edge-has-live-pins (n 2047))
                 (:instance ts-head-logit-slot-state-is-advanced-by-one-sample (n 2047))
                 (:instance ts-head-clock-state-after-uses-the-two-pin-bits
                            (pins (nth 2047 pins)) (prior (ts-head-arithmetic-slot-state 2047 pins prior)))
                 (:instance ts-control-next-phase-is-observed-at-the-next-clock
                            (rst (car (nth 2047 pins))) (rx (cadr (nth 2047 pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 pins prior)))
                 (:instance ts-control-next-phase-is-observed-at-the-next-clock
                            (rst (car (nth 2047 pins))) (rx (cadr (nth 2047 pins)))
                            (next-rst (car (nth 2048 pins))) (next-rx (cadr (nth 2048 pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 pins prior)))
                 (:instance ts-mass-scan-total-observed-after-the-edge
                            (rst (car (nth 2047 pins))) (rx (cadr (nth 2047 pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 pins prior)))
                 (:instance ts-mass-scan-total-observed-after-the-edge
                            (rst (car (nth 2047 pins))) (rx (cadr (nth 2047 pins)))
                            (next-rst (car (nth 2048 pins))) (next-rx (cadr (nth 2048 pins)))
                            (prior (ts-head-arithmetic-slot-state 2047 pins prior))))
           :in-theory (union-theories '(ts-head-arithmetic-slot-env (:e natp) (:e equal) (:e binary-+) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-mass-scan-draw-entry-has-the-complete-reference-total-for-any-next-sample
  (let* ((prior (ts-row-replay clears frame))
         (first (ts-head-arithmetic-slot-env 0 head-pins prior))
         (entry (ts-head-arithmetic-slot-state 262144 head-pins prior))
         (draw-state (ts-head-arithmetic-slot-state 2048 mass-pins entry))
         (env (ts-row-edge-env next-rst next-rx draw-state))
         (scores (ts-head-maximum-reference-score-vector pos ram tape))
         (table (car (car (acl2::tp-get :exp (acl2::stories260k-fixed-rom))))))
    (implies (and (ts-head-maximum-qualified-scan-p clears head-pins frame)
                  (equal (svex-eval (ts-control-phase-form) first) 0)
                  (ts-head-logit-frame-realizes-reference-normalization-p
                   frame (ts-head-logit-reference-normalization pos ram tape) tape)
                  (<= 2048 (len mass-pins))
                  (ts-head-clock-uncanceled-window-p mass-pins entry 0))
             (and (equal (svex-eval (ts-control-phase-form) env) 5)
                  (unsigned-byte-p 40 (svex-eval (ts-mass-scan-total-form) env))
                  (equal (svex-eval (ts-mass-scan-total-form) env)
                         (acl2::ts-total (acl2::ts-masses scores (acl2::ts-maximum scores) table))))))
  :hints (("Goal"
           :use (ts-mass-scan-fitted-draw-starts-with-the-complete-reference-total
                 (:instance ts-mass-scan-draw-entry-registers-are-independent-of-next-pins
                            (pins mass-pins)
                            (prior (ts-head-arithmetic-slot-state 262144 head-pins (ts-row-replay clears frame)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
