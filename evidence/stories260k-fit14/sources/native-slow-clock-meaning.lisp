(in-package "SV")
(include-book "native-slow-clock-project" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "slow-clock-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-slow-clock-env-lookup-of-cons
  (equal (svex-env-lookup k (cons (cons key val) rest))
         (if (equal (svar-fix k) key)
             (4vec-fix val)
           (svex-env-lookup k rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(defund s14-slow-clock-control-template (rootp)
  (b* ((terminal (m5d-vg-all
          (list "busy" (m5d-vg-test '=== "iteration" (if rootp 22 63)))))
       (launch (m5d-vg-all (list "live" (m5d-vg-test '=== "age" 2)
          (m5d-vg-test '=== "busy" 0) (m5d-vg-test '=== "valid" 0))))
       (consume (m5d-vg-all (list "live" "valid" (m5d-vg-test '=== "age" 127))))
       (reset-released (m5d-vg-all (list "reset" "permit")))
       (busy (s14-slow-projected-control-select launch 1
                (s14-slow-projected-control-select terminal 0 "busy")))
       (valid (s14-slow-projected-control-select terminal 1
                 (s14-slow-projected-control-select consume 0 "valid")))
       (nextcount (s14-slow-projected-control-select launch 0
                (s14-slow-projected-control-select terminal "iteration"
                  (s14-slow-projected-control-select "busy"
                    (s14-public-limit-term (if rootp 5 6) (svex-call '+ (list "iteration" 1)))
                    "iteration")))))
    (list (s14-slow-projected-control-select reset-released busy 0)
          (s14-slow-projected-control-select reset-released valid 0)
          (s14-slow-projected-control-select reset-released nextcount 0))))

(defund s14-slow-clock-control-map (rootp)
  (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
       (age (nth 3 cursor))
       (op (car (m5d-vg-decoder)))
       (live (m5d-vg-all (list (m5d-vg-test '=== (car cursor) 1)
                              (m5d-vg-test '=== (cadr cursor) 0)
                              (m5d-vg-test '=== op (if rootp 11 9)))))
       (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
       (permit (m5d-vg-contact "chip/service/n216_7"))
       (busy (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :busy))))
       (valid (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :valid))))
       (count (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :iteration)))))
    (list (cons "reset" rst) (cons "permit" permit) (cons "live" live) (cons "age" age)
          (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))

(defun s14-recompose-slow-clock (rootp)
  (let ((binding (s14-slow-clock-control-map rootp))) (with-fast-alist binding
    (svexlist-subst (s14-slow-clock-control-template rootp) binding))))

(defund s14-fitted-slow-clock-terms (rootp)
  (list (s14-slow-projected-control-next rootp :busy)
        (s14-slow-projected-control-next rootp :valid)
        (s14-slow-projected-control-next rootp :iteration)))

(assert-event (and (equal (s14-recompose-slow-clock t) (s14-fitted-slow-clock-terms t))
                   (equal (s14-recompose-slow-clock nil) (s14-fitted-slow-clock-terms nil))))

(defund s14-eval-slow-clock-template (rootp reset permit live age busy valid count)
  (svexlist-eval (s14-slow-clock-control-template rootp)
     (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age)
           (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))

(defun s14-slow-width-terms (names widths)
 (if (endp names) nil
   (cons (s14-public-limit-term (car widths) (svex-var (car names)))
         (s14-slow-width-terms (cdr names) (cdr widths)))))
(defund s14-slow-width-map (rootp)
 (b* ((names '("reset" "permit" "live" "age" "busy" "valid" "iteration"))
      (widths (list 1 1 1 7 1 1 (if rootp 5 6))))
   (pairlis$ names (s14-slow-width-terms names widths))))

(defund s14-eval-bounded-slow-clock-template (rootp reset permit live age busy valid count)
  (svexlist-eval
     (svexlist-subst (s14-slow-clock-control-template rootp) (s14-slow-width-map rootp))
     (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age)
           (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))

(local
 (defthmd s14-slow-width-concat-preserves-each-typed-parameter
  (implies (and (member-equal width '(1 5 6 7))
                (unsigned-byte-p width (svex-env-lookup key env))
                (svar-p key))
    (equal (svex-eval (s14-public-limit-term width (svex-var key)) env)
           (svex-env-lookup key env)))
  :hints (("Goal"
    :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-concat
                       4vec->upper 4vec->lower 4vec logapp 2vec-p 2vec->val 2vec
                       bitops::loghead-identity)))))

(local
 (defthmd s14-typed-slow-parameters-are-unchanged-by-the-width-map
   (implies (and (booleanp rootp) (bitp reset) (bitp permit) (bitp live)
                 (unsigned-byte-p 7 age) (bitp busy) (bitp valid)
                 (unsigned-byte-p (if rootp 5 6) count))
    (let ((env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age)
                     (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (equal (svex-alist-eval (s14-slow-width-map rootp) env) env)))
   :hints (("Goal"
     :use (      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "reset") (width 1) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "permit") (width 1) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "live") (width 1) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "age") (width 7) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "busy") (width 1) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "valid") (width 1) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count))))
      (:instance s14-slow-width-concat-preserves-each-typed-parameter (key "iteration") (width (if rootp 5 6)) (env (list (cons "reset" reset) (cons "permit" permit) (cons "live" live) (cons "age" age) (cons "busy" busy) (cons "valid" valid) (cons "iteration" count)))))
     :in-theory (union-theories '(svex-alist-eval bitp booleanp unsigned-byte-p integer-range-p
                     s14-slow-clock-env-lookup-of-cons 4vec-fix-of-4vec
                     4vec-p-when-integerp
                     (:e s14-slow-width-map) (:e member-equal) (:e svar-p)
                     (:e svar-fix) (:e svex-var) (:e 4vec-fix) (:e s14-public-limit-term)
                     (:e endp) (:e car) (:e cdr) (:e expt) (:e <) (:e integerp)
                     car-cons cdr-cons)
                    (theory 'minimal-theory))
     :cases ((equal rootp nil)) :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-bounded-and-unbounded-slow-templates-agree-on-typed-input
   (implies (and (booleanp rootp) (bitp reset) (bitp permit) (bitp live)
                 (unsigned-byte-p 7 age) (bitp busy) (bitp valid)
                 (unsigned-byte-p (if rootp 5 6) count))
     (equal (s14-eval-bounded-slow-clock-template rootp reset permit live age busy valid count)
            (s14-eval-slow-clock-template rootp reset permit live age busy valid count)))
   :hints (("Goal"
     :use (s14-typed-slow-parameters-are-unchanged-by-the-width-map)
     :in-theory (union-theories '(s14-eval-bounded-slow-clock-template s14-eval-slow-clock-template
                                  svexlist-eval-of-svexlist-subst) (theory 'minimal-theory))))))

(fgl::def-fgl-thm s14-bounded-slow-clock-formula-root
 (implies (and (bitp reset) (bitp permit) (bitp live)
               (unsigned-byte-p 7 age) (bitp busy) (bitp valid)
               (not (and (equal busy 1) (equal valid 1)))
               (unsigned-byte-p 5 count)
               (implies (equal busy 1) (<= count 22)))
   (equal (s14-eval-bounded-slow-clock-template t reset permit live age busy valid count)
     (if (and (equal reset 1) (equal permit 1))
       (acl2::m5d-slow-age-clock 22 busy valid count
         (and (equal live 1) (equal age 2)) (and (equal live 1) (equal age 127)))
       '(0 0 0))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable s14-eval-bounded-slow-clock-template s14-slow-clock-control-template
           acl2::m5d-slow-age-clock s14-slow-projected-control-select m5d-vg-test m5d-vg-all
           s14-public-limit-term s14-slow-width-map s14-slow-width-terms))))

(fgl::def-fgl-thm s14-bounded-slow-clock-formula-divider
 (implies (and (bitp reset) (bitp permit) (bitp live)
               (unsigned-byte-p 7 age) (bitp busy) (bitp valid)
               (not (and (equal busy 1) (equal valid 1)))
               (unsigned-byte-p 6 count)
               (implies (equal busy 1) (<= count 63)))
   (equal (s14-eval-bounded-slow-clock-template nil reset permit live age busy valid count)
     (if (and (equal reset 1) (equal permit 1))
       (acl2::m5d-slow-age-clock 63 busy valid count
         (and (equal live 1) (equal age 2)) (and (equal live 1) (equal age 127)))
       '(0 0 0))))
 :rule-classes nil
 :hints (("Goal" :in-theory (enable s14-eval-bounded-slow-clock-template s14-slow-clock-control-template
           acl2::m5d-slow-age-clock s14-slow-projected-control-select m5d-vg-test m5d-vg-all
           s14-public-limit-term s14-slow-width-map s14-slow-width-terms))))


(defthm s14-small-slow-clock-formula-is-the-program-age-clock
 (implies (and (booleanp rootp) (bitp reset) (bitp permit) (bitp live)
               (unsigned-byte-p 7 age) (bitp busy) (bitp valid)
               (not (and (equal busy 1) (equal valid 1)))
               (unsigned-byte-p (if rootp 5 6) count)
               (implies (equal busy 1) (<= count (if rootp 22 63))))
   (equal (s14-eval-slow-clock-template rootp reset permit live age busy valid count)
     (if (and (equal reset 1) (equal permit 1))
       (acl2::m5d-slow-age-clock (if rootp 22 63) busy valid count
         (and (equal live 1) (equal age 2)) (and (equal live 1) (equal age 127)))
       '(0 0 0))))
 :rule-classes nil
 :hints (("Goal"
    :use (s14-bounded-slow-clock-formula-root
           s14-bounded-slow-clock-formula-divider
           s14-bounded-and-unbounded-slow-templates-agree-on-typed-input)
    :in-theory (union-theories '(booleanp) (theory 'minimal-theory))
    :cases ((equal rootp nil)) :do-not-induct t)))
