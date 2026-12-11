(in-package "SV")
(include-book "source-pre-head-hold-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))

(defun s03-local-bank-read-enable-paths (banks)
  (if (endp banks) nil
    (b* (((list bank read & stored bits) (car banks))
         (rest (s03-local-bank-read-enable-paths (cdr banks))))
      (cond ((member-eq bank '(:kc :vc)) rest)
            (stored (append (s260-scalar-fetch-ports
                              bits (concatenate 'string (cadr (assoc-eq bank *s14-operand-ports*)) "_bit"))
                            rest))
            (t (cons (cons "core" read) rest))))))

; The retirement clock can write a scratch or cache bank. Check the
; enables that generate read rows and the combinational issue contact.
(defconst *s03-retirement-read-and-issue-paths*
  (append (s03-local-bank-read-enable-paths *s14-model-banks*)
          (s260-all-bank-ports '("CEB"))
          '(("tape_ram" . "CEB") ("core" . "weight_read")
            ("core" "rotary_rom" . "CE") ("core" "exponential" . "request_valid_i")
            ("core" . "issue"))))

(local (defconst *s03-retirement-read-and-issue-equations*
  (s03-work-low-equations *s03-retirement-read-and-issue-paths*)))
(local (defconst *s03-retirement-age-key* (make-svar :name '("core" . "age") :delay 1)))
(local (defconst *s03-retirement-age-equations* (s03-work-low-equations *s03-hold-age-paths*)))
(local (defconst *s03-retirement-age-projection*
  (list (cons *s03-retirement-age-key* (car *s03-retirement-age-equations*)))))
(local (defconst *s03-retirement-read-and-issue-zeroes*
  (repeat (len *s03-retirement-read-and-issue-paths*) 0)))

(local (defthmd s03-the-retirement-read-and-issue-equations-use-the-physical-age
  (s03-core-probe-miters-pass-p
   *s03-retirement-read-and-issue-equations*
   (s03-specialize-logit-operands *s03-retirement-read-and-issue-equations*
                                 *s03-retirement-age-projection*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p) (:e s03-specialize-logit-operands))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-retirement-read-and-issue-equations-specialize-to-zero
  (implies (member-equal age '(7 127))
    (s03-four-state-list-equal-p
     (s260-specialize-expressions *s03-retirement-read-and-issue-equations*
                                  (list (cons *s03-retirement-age-key* age)))
     *s03-retirement-read-and-issue-zeroes*))
  :hints (("Goal" :cases ((equal age 7))
           :in-theory (union-theories '(member-equal car-cons cdr-cons
                                        (:e s03-four-state-list-equal-p) (:e s260-specialize-expressions)
                                        (:e equal) (:e endp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-actual-retirement-age-binds-the-specialized-environment
  (implies (and (integerp age) (equal (svexlist-eval *s03-retirement-age-equations* env) (list age)))
    (s260-binding-agrees-p (list (cons *s03-retirement-age-key* age))
      (append (svex-alist-eval *s03-retirement-age-projection* env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-binding-agrees-p svex-alist-eval svex-alist-eval-aux
                                        svexlist-eval-of-cons svexlist-eval-nil svex-env-lookup-of-cons-split
                                        4vec-fix 4vec-p (:e svex-kind) (:e svar-p) (:e svar-fix)
                                        car-cons cdr-cons cons-equal binary-append endp (:e endp) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-specializing-retirement-enables-to-the-checked-age-projection-denotes-the-rebound-clock
  (equal (svexlist-eval (s03-specialize-logit-operands xs binds) env)
         (svexlist-eval xs (append (svex-alist-eval binds env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-specialize-logit-operands return-last
                                        svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-retirement-zero-vector-evaluates-to-itself
  (equal (svexlist-eval (repeat count 0) env) (repeat count 0))
  :hints (("Goal" :induct (repeat count 0) :in-theory (enable repeat svexlist-eval)))))

(local (defthmd s03-a-retirement-age-is-an-integer
  (implies (member-equal age '(7 127)) (integerp age))))

(local (defthmd s03-the-actual-retirement-clock-keeps-the-read-and-issue-gates-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal age '(7 127))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (equal (s03-measured-paths *s03-retirement-read-and-issue-paths* pre)
             *s03-retirement-read-and-issue-zeroes*)))
  :hints (("Goal"
           :use (s03-the-retirement-read-and-issue-equations-use-the-physical-age
                 s03-the-retirement-read-and-issue-equations-specialize-to-zero
                 s03-the-actual-retirement-age-binds-the-specialized-environment
                 s03-a-retirement-age-is-an-integer
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-hold-age-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-retirement-read-and-issue-paths*))
                 (:instance s03-core-probe-miters-denote (xs *s03-retirement-read-and-issue-equations*)
                            (ys (s03-specialize-logit-operands *s03-retirement-read-and-issue-equations*
                                                              *s03-retirement-age-projection*)))
                 (:instance s03-specializing-retirement-enables-to-the-checked-age-projection-denotes-the-rebound-clock
                            (xs *s03-retirement-read-and-issue-equations*) (binds *s03-retirement-age-projection*))
                 (:instance s260-specialized-expressions-denote (xs *s03-retirement-read-and-issue-equations*)
                            (bindings (list (cons *s03-retirement-age-key* age)))
                            (env (append (svex-alist-eval *s03-retirement-age-projection* env) env)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions *s03-retirement-read-and-issue-equations*
                                  (list (cons *s03-retirement-age-key* age))))
                            (ys *s03-retirement-read-and-issue-zeroes*)
                            (env (append (svex-alist-eval *s03-retirement-age-projection* env) env)))
                 (:instance s03-the-retirement-zero-vector-evaluates-to-itself
                            (count (len *s03-retirement-read-and-issue-paths*))
                            (env (append (svex-alist-eval *s03-retirement-age-projection* env) env))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s260-specialize-expressions) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-observer-probes-leave-unshadowed-retirement-gates-alone
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-fitted-retirement-gates-are-unshadowed
  (not (intersectp-equal (s03-output-keys *s03-retirement-read-and-issue-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-observer-sees-no-memory-read-or-combinational-issue-enable-at-retirement
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (member-equal age '(7 127))
                  (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
      (s03-all-observed-pins-zero-p *s03-retirement-read-and-issue-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-fitted-retirement-gates-are-unshadowed
                 s03-the-actual-retirement-clock-keeps-the-read-and-issue-gates-low
                 (:instance s03-observer-probes-leave-unshadowed-retirement-gates-alone
                            (paths *s03-retirement-read-and-issue-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-retirement-read-and-issue-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
