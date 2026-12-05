(in-package "SV")
(include-book "fitted-probability-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; The probability ROM returns zero when the fitted Q16 difference lands in
; the truncated tail. Use a one-bit Boolean for the physical RESET pin.
(defun ts-probability-difference-var ()
  (svex-var (s14-public-register-key '("sampler" . "difference"))))

(defun ts-probability-high-nonzero ()
  (s14-public-limit-term 1
   (svex-call 'uor (list (svex-call 'partsel (list 12 20 (ts-probability-difference-var)))))))

(defun ts-probability-enable-guard ()
  (svex-call '=== (list (ts-probability-contact 0 "CE" nil) 1)))

(defun ts-probability-qualified-reset (rhs)
  (svex-call '?* (list (ts-probability-enable-guard) rhs 0)))

(defconst *ts-probability-difference-masks*
  (list (cons (s14-public-register-key '("sampler" . "difference")) #xffffffff)))

(make-event
 (b* ((lhs (ts-probability-qualified-reset (ts-probability-contact 0 "RESET" nil)))
      (rhs (ts-probability-qualified-reset (ts-probability-high-nonzero)))
      (pf (s14-public-proof-for-difference (s14-public-bit-difference lhs rhs)
                                           *ts-probability-difference-masks*)))
   (value `(defthmd ts-probability-enabled-reset-is-the-index-cutoff
     (implies (svex-env-boolmasks-ok env *ts-probability-difference-masks*)
              (equal (svex-eval (ts-probability-qualified-reset (ts-probability-contact 0 "RESET" nil)) env)
                     (svex-eval (ts-probability-qualified-reset (ts-probability-high-nonzero)) env)))
     :hints (("Goal" :use ((:instance s14-public-verified-outputs-agree
                                      (lhs (ts-probability-qualified-reset (ts-probability-contact 0 "RESET" nil)))
                                      (rhs (ts-probability-qualified-reset (ts-probability-high-nonzero)))
                                      (masks *ts-probability-difference-masks*) (proof ',pf)))
              :in-theory (union-theories '((:e ts-probability-qualified-reset) (:e ts-probability-contact)
                                           (:e ts-probability-high-nonzero) (:e s14-public-bit-difference)
                                           (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                                         (theory 'minimal-theory))
              :do-not '(preprocess) :do-not-induct t))))))

(defthmd ts-probability-defined-difference-suffices-for-the-cutoff-mask
  (implies (integerp (svex-eval (ts-probability-difference-var) env))
           (svex-env-boolmasks-ok env *ts-probability-difference-masks*))
  :hints (("Goal" :in-theory (enable ts-probability-difference-var ts-probability-variable-is-its-environment-binding
                                    svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp))))

(defthmd ts-probability-true-guard-selects-the-expression
  (implies (equal (svex-eval en env) 1)
           (equal (svex-eval (svex-call '?* (list (svex-call '=== (list en 1)) rhs 0)) env)
                  (svex-eval rhs env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-=== 4vec-?* 3vec-?*))))

(defthmd ts-probability-enable-selects-the-reset-bit
  (implies (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1)
           (equal (svex-eval (ts-probability-qualified-reset rhs) env)
                  (svex-eval rhs env)))
  :hints (("Goal" :use ((:instance ts-probability-true-guard-selects-the-expression
                                   (en (ts-probability-contact 0 "CE" nil))))
           :in-theory (union-theories '(ts-probability-qualified-reset ts-probability-enable-guard)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(fgl::def-fgl-thm ts-probability-high-twenty-bits-are-the-numerical-cutoff
  (implies (unsigned-byte-p 32 diff)
           (equal (4vec-concat 1 (4vec-reduction-or (4vec-part-select 12 20 diff)) 0)
                  (if (< diff 4096) 0 1)))
  :rule-classes nil)

(defthmd ts-probability-high-nonzero-is-its-numerical-cutoff
  (implies (unsigned-byte-p 32 (svex-eval (ts-probability-difference-var) env))
           (equal (svex-eval (ts-probability-high-nonzero) env)
                  (if (< (svex-eval (ts-probability-difference-var) env) 4096) 0 1)))
  :hints (("Goal"
           :use ((:instance ts-probability-high-twenty-bits-are-the-numerical-cutoff
                            (diff (svex-eval (ts-probability-difference-var) env))))
           :in-theory (e/d (ts-probability-high-nonzero s14-public-limit-term
                            svex-eval svexlist-eval svex-apply)
                           (ts-probability-difference-var 4vec-concat 4vec-reduction-or 4vec-part-select))
           :do-not-induct t)))

(defthmd ts-probability-enabled-bank-reset-is-the-numerical-cutoff
  (implies (and (unsigned-byte-p 32 (svex-eval (ts-probability-difference-var) env))
                (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1))
           (equal (svex-eval (ts-probability-contact 0 "RESET" nil) env)
                  (if (< (svex-eval (ts-probability-difference-var) env) 4096) 0 1)))
  :hints (("Goal" :use (ts-probability-enabled-reset-is-the-index-cutoff
                        ts-probability-defined-difference-suffices-for-the-cutoff-mask
                        ts-probability-high-nonzero-is-its-numerical-cutoff
                        (:instance ts-probability-enable-selects-the-reset-bit
                                   (rhs (ts-probability-contact 0 "RESET" nil)))
                        (:instance ts-probability-enable-selects-the-reset-bit
                                   (rhs (ts-probability-high-nonzero))))
           :in-theory (union-theories '((:type-prescription acl2::unsigned-byte-p)
                                        (:forward-chaining acl2::unsigned-byte-p-forward))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-address-is-the-physical-low-twelve-bits
  (equal (svex-rewrite-top (ts-probability-address-form 0))
         (svex-call 'concat (list 12 (ts-probability-difference-var) 0)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-probability-address-form)
                                              (:e ts-probability-difference-var) (:e svex-call)
                                              (:e svex-rewrite-top) (:e cons) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd ts-probability-integer-address-concat-is-loghead
  (implies (integerp d)
           (equal (4vec-concat 12 d 0) (loghead 12 d)))
  :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec 4vec-p))))

(defthmd ts-probability-enabled-bank-address-is-the-low-twelve-bits
  (let ((d (svex-eval (ts-probability-difference-var) env)))
    (implies (unsigned-byte-p 32 d)
             (equal (svex-eval (ts-probability-address-form 0) env) (loghead 12 d))))
  :hints (("Goal" :use (ts-probability-address-is-the-physical-low-twelve-bits
                        (:instance svex-rewrite-top-correct (x (ts-probability-address-form 0)))
                        (:instance ts-row-eval-constant-width-concat
                                   (width 12) (low (ts-probability-difference-var)) (high 0))
                        (:instance ts-probability-integer-address-concat-is-loghead
                                   (d (svex-eval (ts-probability-difference-var) env))))
           :in-theory (union-theories '(ts-row-eval-of-integer (:e natp)
                                        (:forward-chaining acl2::unsigned-byte-p-forward))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-enabled-inputs-are-the-fitted-index-and-cutoff
  (let ((d (svex-eval (ts-probability-difference-var) env)))
    (implies (and (unsigned-byte-p 32 d)
                  (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1))
             (equal (ts-probability-input-samples 0 env)
                    (list 1 (if (< d 4096) 0 1) (loghead 12 d)))))
  :hints (("Goal" :use (ts-probability-enabled-bank-reset-is-the-numerical-cutoff
                        ts-probability-enabled-bank-address-is-the-low-twelve-bits)
           :in-theory (union-theories '(ts-probability-input-samples ts-probability-bank-inputs
                                        svexlist-eval-of-cons svexlist-eval-nil)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-low-address-is-a-legal-table-index
  (implies (unsigned-byte-p 32 d)
           (and (unsigned-byte-p 12 (loghead 12 d))
                (implies (< d 4096) (equal (loghead 12 d) d))))
  :hints (("Goal" :in-theory (e/d (unsigned-byte-p integer-range-p) (loghead)))))

(defthmd ts-fitted-probability-lookup-is-the-mass-at-the-fitted-difference
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-state-after prior (list rst rx)))
         (d (svex-eval (ts-probability-difference-var) env)))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 32 d)
                  (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1))
             (equal (svex-eval (ts-probability-observed-mass) (ts-row-edge-env next-rst next-rx after))
                    (if (< d 4096) (nth d (exp-words)) 0))))
  :hints (("Goal" :use ((:instance ts-probability-enabled-inputs-are-the-fitted-index-and-cutoff
                                   (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-probability-low-address-is-a-legal-table-index
                                    (d (svex-eval (ts-probability-difference-var) (ts-row-edge-env rst rx prior))))
                         (:instance ts-fitted-probability-lookup-reaches-the-sampler-mass-bus
                                    (index (loghead 12 (svex-eval (ts-probability-difference-var)
                                                                   (ts-row-edge-env rst rx prior))))
                                    (reset (if (< (svex-eval (ts-probability-difference-var)
                                                              (ts-row-edge-env rst rx prior)) 4096) 0 1))))
           :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-computed-index-fits-the-register
  (unsigned-byte-p 32 (logtail 8 (loghead 40 difference)))
  :hints (("Goal" :in-theory (e/d (bitops::logtail-of-loghead)
                                  (logtail loghead unsigned-byte-p)))))

(defthmd ts-probability-trained-mass-is-defined-at-a-small-index
  (implies (and (unsigned-byte-p 32 index) (< index 4096))
           (equal (nfix (nth index (exp-words))) (nth index (exp-words))))
  :hints (("Goal" :use ((:instance s14-exp-legal-model-word (i index)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (nth exp-words (:e exp-words) s14-exp-legal-model-word)))))

(defthmd ts-fitted-probability-lookup-returns-the-signed-score-mass
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-state-after prior (list rst rx)))
         (index (logtail 8 (loghead 40 (- best score)))))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                  (<= (logext 40 score) (logext 40 best))
                  (equal (svex-eval (ts-probability-difference-var) env) index)
                  (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1))
             (equal (svex-eval (ts-probability-observed-mass) (ts-row-edge-env next-rst next-rx after))
                    (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))))
  :hints (("Goal" :use (ts-fitted-probability-lookup-is-the-mass-at-the-fitted-difference
                        (:instance ts-probability-computed-index-fits-the-register (difference (- best score)))
                        (:instance ts-probability-trained-mass-is-defined-at-a-small-index
                                   (index (logtail 8 (loghead 40 (- best score)))))
                        (:instance ts-probability-lookup-at-fitted-index-is-the-mass (table (exp-words))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))
