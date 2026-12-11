(in-package "SV")
(include-book "source-head-mac-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-address-buses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The rotary primitive address and the exponential input use separate port contracts.
(assert-event
  (equal (take 4 (s260-address-output-paths))
         '(("core" . "weight_addr") ("core" "rotary_rom" . "AD")
           ("core" . "tape_addr") ("core" . "exp_index"))))

(defund s03-pre-head-measured-address-paths ()
  (let ((paths (s260-address-output-paths)))
    (list* (car paths) (caddr paths) (cddddr paths))))

(defund s03-pre-head-reference-address-words (pc)
  (let ((words (s260-address-fields (nth pc (s260-address-table)))))
    (list* (car words) (caddr words) (cddddr words))))

(defconst *s03-physical-pre-head-address-expressions* (s03-work-low-equations (s03-pre-head-measured-address-paths)))

(defund s03-pre-head-address-bindings (pre)
  (pairlis$ *s260-address-variables* (s03-measured-paths (s260-address-input-paths) pre)))

(defund s03-pre-head-actual-address-row (pc)
  (s03-specialize-logit-operands *s03-physical-pre-head-address-expressions*
                                 (list (cons *s03-core-saved-pc-key* pc))))

(defund s03-pre-head-expected-address-row (pc)
  (s03-pre-probe-cut-expressions *s260-address-variables* (s260-address-input-paths)
                                 (s03-pre-head-reference-address-words pc)))

(defun s03-pre-head-address-row-check-p (pc)
  (s03-core-probe-miters-pass-p (s03-pre-head-actual-address-row pc) (s03-pre-head-expected-address-row pc)))

(defun s03-pre-head-address-rows-check-p (bound)
  (if (zp bound) t
    (and (s03-pre-head-address-row-check-p (1- bound))
         (s03-pre-head-address-rows-check-p (1- bound)))))

(local (defthmd s03-the-measured-address-ports-agree-at-every-pre-head-instruction
  (and (s03-pre-head-address-rows-check-p 98)
       (s03-core-probe-miters-pass-p
         *s03-physical-pre-head-address-expressions*
         (s03-specialize-logit-operands *s03-physical-pre-head-address-expressions*
                                        *s03-crop-core-arg-pc-binding*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-head-address-rows-check-p)
                                        (:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-address-rows-cover-each-instruction-within-the-bound
  (implies (and (natp pc) (< pc (nfix bound)) (s03-pre-head-address-rows-check-p bound))
    (s03-pre-head-address-row-check-p pc))
  :hints (("Goal" :induct (s03-pre-head-address-rows-check-p bound)
           :in-theory (disable s03-pre-head-address-row-check-p (s03-pre-head-address-row-check-p))))))

(local (defthmd s03-the-physical-address-expressions-evaluate-with-the-bound-program-counter
  (equal (svexlist-eval (s03-specialize-logit-operands xs bindings) env)
         (svexlist-eval xs (append (svex-alist-eval bindings env) env)))
  :hints (("Goal" :in-theory (union-theories '(s03-specialize-logit-operands return-last svexlist-rewrite-top-correct
                                              svexlist-eval-of-svexlist-compose)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-an-address-pc-literal-evaluates-to-its-own-word
  (implies (natp pc) (equal (svex-eval pc env) pc))
  :hints (("Goal" :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix)))))

(local (defthmd s03-the-address-pc-crop-equals-the-literal-instruction-address
  (implies (and (natp pc) (equal (svex-eval *s03-output-core-pc-is-cropped* env) pc))
    (equal (svex-alist-eval *s03-crop-core-arg-pc-binding* env)
           (svex-alist-eval (list (cons *s03-core-saved-pc-key* pc)) env)))
  :hints (("Goal"
           :use s03-an-address-pc-literal-evaluates-to-its-own-word
           :in-theory (union-theories '(svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-pre-head-physical-address-ports-evaluate-to-the-reference-row-at-the-cropped-pc
  (implies (and (natp pc) (< pc 98) (equal (svex-eval *s03-output-core-pc-is-cropped* env) pc))
    (equal (svexlist-eval *s03-physical-pre-head-address-expressions* env)
           (svexlist-eval (s03-pre-head-expected-address-row pc) env)))
  :hints (("Goal"
           :use (s03-the-measured-address-ports-agree-at-every-pre-head-instruction
                 (:instance s03-the-checked-address-rows-cover-each-instruction-within-the-bound (bound 98))
                 s03-the-address-pc-crop-equals-the-literal-instruction-address
                 (:instance s03-core-probe-miters-denote
                            (xs *s03-physical-pre-head-address-expressions*)
                            (ys (s03-specialize-logit-operands *s03-physical-pre-head-address-expressions*
                                                               *s03-crop-core-arg-pc-binding*)))
                 (:instance s03-core-probe-miters-denote
                            (xs (s03-pre-head-actual-address-row pc))
                            (ys (s03-pre-head-expected-address-row pc)))
                 (:instance s03-the-physical-address-expressions-evaluate-with-the-bound-program-counter
                            (xs *s03-physical-pre-head-address-expressions*)
                            (bindings *s03-crop-core-arg-pc-binding*))
                 (:instance s03-the-physical-address-expressions-evaluate-with-the-bound-program-counter
                            (xs *s03-physical-pre-head-address-expressions*)
                            (bindings (list (cons *s03-core-saved-pc-key* pc)))))
           :in-theory (union-theories '(s03-pre-head-address-row-check-p s03-pre-head-actual-address-row (:e nfix))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (pc (s03-head-contact "pc" pre)))
    (implies (and (natp pc) (< pc 98))
      (equal (s03-measured-paths (s03-pre-head-measured-address-paths) pre)
             (svexlist-eval (s03-pre-head-reference-address-words pc) (s03-pre-head-address-bindings pre)))))
  :hints (("Goal"
           :use ((:instance s03-the-pre-head-physical-address-ports-evaluate-to-the-reference-row-at-the-cropped-pc
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths (s03-pre-head-measured-address-paths)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths (s260-address-input-paths)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-logit-operand-register-paths*))
                 (:instance svex-alist-eval-of-pairlis$ (keys *s260-address-variables*)
                            (vals (s03-work-low-equations (s260-address-input-paths)))))
           :in-theory (union-theories '(s03-pre-head-address-bindings s03-pre-head-expected-address-row
                                        s03-head-contact s03-measured-paths s03-pre-probe-cut-expressions
                                        (:e s03-work-low-equations) (:e s03-known-measured-paths-p)
                                        (:e s260-address-input-paths) (:e s03-pre-head-measured-address-paths)
                                        (:e svarlist-p) (:e len) (:e svar) car-cons cdr-cons cons-equal
                                        svexlist-eval-of-cons return-last svexlist-rewrite-top-correct
                                        svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
