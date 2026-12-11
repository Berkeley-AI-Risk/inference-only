(in-package "SV")
(include-book "source-pre-head-hold-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(local (defconst *s03-iterative-hold-work-gate-equations*
  (s03-work-low-equations *s03-parked-core-observed-gate-paths*)))
(local (defconst *s03-iterative-hold-age-equations* (s03-work-low-equations *s03-hold-age-paths*)))
(local (defconst *s03-iterative-hold-age-key* (make-svar :name '("core" . "age") :delay 1)))
(local (defconst *s03-iterative-hold-age-binding*
  (list (cons *s03-iterative-hold-age-key* (car *s03-iterative-hold-age-equations*)))))

(local (defund s03-iterative-hold-work-gates-are-zero-at-age-p (age)
  (s03-four-state-list-equal-p
    (s260-specialize-expressions *s03-iterative-hold-work-gate-equations*
                                (list (cons *s03-iterative-hold-age-key* age)))
    *s03-parked-observer-gate-zeroes*)))

; Fast instructions can retire at age seven. The other intermediate ages
; never issue, retire, or fetch, regardless of the current opcode.
(local (defun s03-intermediate-iterative-age-table-checked-p (count)
  (if (zp count) t
    (let ((age (1- count)))
      (and (implies (and (< 2 age) (not (equal age 7)))
             (s03-iterative-hold-work-gates-are-zero-at-age-p age))
           (s03-intermediate-iterative-age-table-checked-p age))))))

(local (defthmd s03-the-iterative-hold-work-gate-table-is-checked-through-age-126
  (s03-intermediate-iterative-age-table-checked-p 127)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-intermediate-iterative-age-table-checked-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-intermediate-age-table-covers-its-numbered-nonretirement-edge
  (implies (and (natp age) (< 2 age) (not (equal age 7)) (< age (nfix count))
                (s03-intermediate-iterative-age-table-checked-p count))
    (s03-iterative-hold-work-gates-are-zero-at-age-p age))
  :hints (("Goal" :induct (s03-intermediate-iterative-age-table-checked-p count)
           :in-theory (e/d (s03-intermediate-iterative-age-table-checked-p)
                           (s03-iterative-hold-work-gates-are-zero-at-age-p))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-long-hold-work-gates-use-the-observed-age
  (s03-core-probe-miters-pass-p
    *s03-iterative-hold-work-gate-equations*
    (s03-specialize-logit-operands *s03-iterative-hold-work-gate-equations* *s03-iterative-hold-age-binding*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-observed-long-hold-age-binds-the-cropped-physical-word
  (implies (and (natp age) (equal (svexlist-eval *s03-iterative-hold-age-equations* env) (list age)))
    (s260-binding-agrees-p (list (cons *s03-iterative-hold-age-key* age))
      (append (svex-alist-eval *s03-iterative-hold-age-binding* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        4vec-fix 4vec-p natp (:e svex-kind) (:e svar-p) (:e svar-fix)
                                        car-cons cdr-cons cons-equal binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-composing-the-long-hold-work-equations-denotes-the-rebound-physical-ports
  (equal (svexlist-eval (s03-specialize-logit-operands xs binds) env)
         (svexlist-eval xs (append (svex-alist-eval binds env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-zero-work-port-vector-preserves-the-vector
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0) :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-the-measured-long-hold-work-gates-are-zero-on-the-checked-intermediate-ages
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (natp age) (< 2 age) (< age 127) (not (equal age 7))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (equal (s03-measured-paths *s03-parked-core-observed-gate-paths* pre)
             *s03-parked-observer-gate-zeroes*)))
  :hints (("Goal"
           :use (s03-the-iterative-hold-work-gate-table-is-checked-through-age-126
                 (:instance s03-the-intermediate-age-table-covers-its-numbered-nonretirement-edge (count 127))
                 s03-the-long-hold-work-gates-use-the-observed-age
                 s03-the-observed-long-hold-age-binds-the-cropped-physical-word
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-hold-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-parked-core-observed-gate-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-iterative-hold-work-gate-equations*)
                            (ys (s03-specialize-logit-operands *s03-iterative-hold-work-gate-equations*
                                                              *s03-iterative-hold-age-binding*)))
                 (:instance s03-composing-the-long-hold-work-equations-denotes-the-rebound-physical-ports
                            (xs *s03-iterative-hold-work-gate-equations*) (binds *s03-iterative-hold-age-binding*))
                 (:instance s260-specialized-expressions-denote (xs *s03-iterative-hold-work-gate-equations*)
                            (bindings (list (cons *s03-iterative-hold-age-key* age)))
                            (env (append (svex-alist-eval *s03-iterative-hold-age-binding* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-iterative-hold-work-gate-equations*
                                    (list (cons *s03-iterative-hold-age-key* age))))
                            (ys *s03-parked-observer-gate-zeroes*)
                            (env (append (svex-alist-eval *s03-iterative-hold-age-binding* env) env)))
                 (:instance s03-evaluating-the-zero-work-port-vector-preserves-the-vector
                            (count (len *s03-parked-core-observed-gate-paths*))
                            (env (append (svex-alist-eval *s03-iterative-hold-age-binding* env) env))))
           :in-theory (union-theories '(s03-iterative-hold-work-gates-are-zero-at-age-p
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e nfix) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-appending-added-observer-ports-keeps-unshadowed-hold-work-values
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-long-hold-work-gates-are-not-shadowed-in-the-core-observer
  (not (intersectp-equal (s03-output-keys *s03-parked-core-observed-gate-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-measured-intermediate-clocks-other-than-age-seven-have-no-work-enables
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (natp age) (< 2 age) (< age 127) (not (equal age 7))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-measured-long-hold-work-gates-are-zero-on-the-checked-intermediate-ages
                 s03-the-long-hold-work-gates-are-not-shadowed-in-the-core-observer
                 (:instance s03-appending-added-observer-ports-keeps-unshadowed-hold-work-values
                            (paths *s03-parked-core-observed-gate-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-parked-core-observed-gate-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

; At age seven only the fast instructions can retire. Specialize the
; measured gates to each divider and square-root instruction in the program.
(local (defconst *s03-age-seven-slow-cursor-paths*
  '(("core" . "age") ("core" . "pc"))))
(local (defconst *s03-age-seven-slow-cursor-equations*
  (s03-work-low-equations *s03-age-seven-slow-cursor-paths*)))
(local (defconst *s03-age-seven-slow-pc-key* (make-svar :name '("core" . "pc") :delay 1)))
(local (defconst *s03-age-seven-slow-bindings*
  (pairlis$ (list *s03-iterative-hold-age-key* *s03-age-seven-slow-pc-key*)
            *s03-age-seven-slow-cursor-equations*)))

(local (defun s03-age-seven-slow-cursor-values (pc)
  (list (cons *s03-iterative-hold-age-key* 7)
        (cons *s03-age-seven-slow-pc-key* pc))))

(local (defund s03-age-seven-slow-work-gates-are-zero-p (pc)
  (s03-four-state-list-equal-p
    (s260-specialize-expressions *s03-iterative-hold-work-gate-equations*
                                (s03-age-seven-slow-cursor-values pc))
    *s03-parked-observer-gate-zeroes*)))

(local (defun s03-age-seven-slow-site-table-checked-p (count)
  (if (zp count) t
    (let ((pc (1- count)))
      (and (implies (member-equal (car (nth pc *s14-pc-insns*)) '(:div :isqrt))
             (s03-age-seven-slow-work-gates-are-zero-p pc))
           (s03-age-seven-slow-site-table-checked-p pc))))))

(local (defthmd s03-the-age-seven-slow-site-work-gates-are-checked
  (s03-age-seven-slow-site-table-checked-p 98)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-age-seven-slow-site-table-checked-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-age-seven-site-table-covers-every-numbered-iterative-site
  (implies (and (natp pc) (< pc (nfix count))
                (member-equal (car (nth pc *s14-pc-insns*)) '(:div :isqrt))
                (s03-age-seven-slow-site-table-checked-p count))
    (s03-age-seven-slow-work-gates-are-zero-p pc))
  :hints (("Goal" :induct (s03-age-seven-slow-site-table-checked-p count)
           :in-theory (e/d (s03-age-seven-slow-site-table-checked-p)
                           (s03-age-seven-slow-work-gates-are-zero-p))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-age-seven-work-gates-use-the-measured-age-and-pc
  (s03-core-probe-miters-pass-p
    *s03-iterative-hold-work-gate-equations*
    (s03-specialize-logit-operands *s03-iterative-hold-work-gate-equations* *s03-age-seven-slow-bindings*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-age-seven-slow-bindings-use-the-physical-cursor-words
  (implies (and (natp pc) (equal (svexlist-eval *s03-age-seven-slow-cursor-equations* env) (list 7 pc)))
    (s260-binding-agrees-p (s03-age-seven-slow-cursor-values pc)
      (append (svex-alist-eval *s03-age-seven-slow-bindings* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-age-seven-slow-cursor-values
                                        s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        4vec-fix 4vec-p natp (:e svex-kind) (:e svar-p) (:e svar-fix)
                                        car-cons cdr-cons cons-equal binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-age-seven-work-gates-are-zero-at-an-iterative-site
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (natp pc) (< pc 98)
                  (member-equal (car (nth pc *s14-pc-insns*)) '(:div :isqrt))
                  (equal (s03-measured-paths *s03-age-seven-slow-cursor-paths* pre) (list 7 pc)))
      (equal (s03-measured-paths *s03-parked-core-observed-gate-paths* pre)
             *s03-parked-observer-gate-zeroes*)))
  :hints (("Goal"
           :use (s03-the-age-seven-slow-site-work-gates-are-checked
                 (:instance s03-the-checked-age-seven-site-table-covers-every-numbered-iterative-site (count 98))
                 s03-the-age-seven-work-gates-use-the-measured-age-and-pc
                 s03-the-age-seven-slow-bindings-use-the-physical-cursor-words
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-age-seven-slow-cursor-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-parked-core-observed-gate-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-iterative-hold-work-gate-equations*)
                            (ys (s03-specialize-logit-operands *s03-iterative-hold-work-gate-equations*
                                                              *s03-age-seven-slow-bindings*)))
                 (:instance s03-composing-the-long-hold-work-equations-denotes-the-rebound-physical-ports
                            (xs *s03-iterative-hold-work-gate-equations*) (binds *s03-age-seven-slow-bindings*))
                 (:instance s260-specialized-expressions-denote (xs *s03-iterative-hold-work-gate-equations*)
                            (bindings (s03-age-seven-slow-cursor-values pc))
                            (env (append (svex-alist-eval *s03-age-seven-slow-bindings* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-iterative-hold-work-gate-equations*
                                                             (s03-age-seven-slow-cursor-values pc)))
                            (ys *s03-parked-observer-gate-zeroes*)
                            (env (append (svex-alist-eval *s03-age-seven-slow-bindings* env) env)))
                 (:instance s03-evaluating-the-zero-work-port-vector-preserves-the-vector
                            (count (len *s03-parked-core-observed-gate-paths*))
                            (env (append (svex-alist-eval *s03-age-seven-slow-bindings* env) env))))
           :in-theory (union-theories '(s03-age-seven-slow-work-gates-are-zero-p
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e nfix) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-observed-age-seven-and-pc-project-from-the-full-cursor
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc 7 i j k ell pos limit))
    (equal (s03-measured-paths *s03-age-seven-slow-cursor-paths* pre) (list 7 pc)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-observed-age-seven-iterative-clock-has-no-core-work-enables
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (natp pc) (< pc 98)
                  (member-equal (car (nth pc *s14-pc-insns*)) '(:div :isqrt))
                  (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                         (list 1 0 pc 7 i j k ell pos limit)))
      (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-measured-age-seven-work-gates-are-zero-at-an-iterative-site
                 (:instance s03-the-observed-age-seven-and-pc-project-from-the-full-cursor
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-the-long-hold-work-gates-are-not-shadowed-in-the-core-observer
                 (:instance s03-appending-added-observer-ports-keeps-unshadowed-hold-work-values
                            (paths *s03-parked-core-observed-gate-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-parked-core-observed-gate-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons
                                        (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
