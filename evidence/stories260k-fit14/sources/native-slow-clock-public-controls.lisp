(in-package "SV")
(include-book "native-cursor-slow-status" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-slow-direct" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defund s14-slow-projected-control-rows (rootp kind)
  (cond ((and rootp (equal kind :busy)) (take 3 *s14-cursor-slow-status-fields*))
        ((and rootp (equal kind :valid)) (take 3 (nthcdr 3 *s14-cursor-slow-status-fields*)))
        ((and (not rootp) (equal kind :busy)) (take 3 (nthcdr 6 *s14-cursor-slow-status-fields*)))
        ((equal kind :valid) (take 3 (nthcdr 9 *s14-cursor-slow-status-fields*)))
        (t (list (nth (if rootp 20 19) *s14-cursor-slow-status-fields*)))))

(defund s14-slow-projected-control-guard (rootp)
  (let ((busy (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :busy))))
        (valid (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :valid)))))
    (m5d-vg-test '=== (svex-call 'bitand (list busy valid)) 0)))

(defun s14-slow-projected-control-select (condition value other)
  (svex-call '? (list condition value other)))

(defund s14-slow-projected-control-next (rootp kind)
  (b* ((cursor (m5d-vg-prior-terms *m5d-vg-cursor-fields*))
       (age (nth 3 cursor))
       (op (car (m5d-vg-decoder)))
       (rst (s14-public-limit-term 1 (svex-var "service_rst_n")))
       (permit (m5d-vg-contact "chip/service/n216_7"))
       (clear (m5d-vg-all (list rst permit)))
       (live (m5d-vg-all (list (m5d-vg-test '=== (car cursor) 1)
                              (m5d-vg-test '=== (cadr cursor) 0)
                              (m5d-vg-test '=== op (if rootp 11 9)))))
       (busy (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :busy))))
       (valid (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :valid))))
       (count (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :iteration))))
       (terminal (m5d-vg-all (list busy (m5d-vg-test '=== count (if rootp 22 63)))))
       (launch (m5d-vg-all (list live (m5d-vg-test '=== age 2)
                                (m5d-vg-test '=== busy 0) (m5d-vg-test '=== valid 0))))
       (consume (m5d-vg-all (list live valid (m5d-vg-test '=== age 127))))
       (q
        (case kind
          (:busy (s14-slow-projected-control-select launch 1
                   (s14-slow-projected-control-select terminal 0 busy)))
          (:valid (s14-slow-projected-control-select terminal 1
                    (s14-slow-projected-control-select consume 0 valid)))
          (otherwise
           (s14-slow-projected-control-select launch 0
             (s14-slow-projected-control-select terminal count
               (s14-slow-projected-control-select busy
                 (s14-public-limit-term (if rootp 5 6) (svex-call '+ (list count 1))) count)))))))
    (s14-slow-projected-control-select clear q 0)))

(defun s14-slow-projected-control-certificate (rootp kind row name)
  (declare (xargs :mode :program))
  (b* ((guard (s14-slow-projected-control-guard rootp))
       (actual (s14-public-risen-term row))
       (want (s14-slow-projected-control-next rootp kind))
       (error (s14-slow-direct-error guard actual want))
       (masks *s14-cursor-slow-control-input-masks*)
       (proof (s14-snapshot-checked-region-certificate error masks)))
    `(defthmd ,name
       (implies (and (s14-cursor-slow-control-inputs-known env)
                     (equal (svex-eval (s14-slow-projected-control-guard ',rootp) env) 1))
         (equal (svex-eval (s14-public-risen-term ',row) env)
                (svex-eval (s14-slow-projected-control-next ',rootp ',kind) env)))
       :hints (("Goal"
         :use ((:instance s14-native-verified-live-clock-word-agreement
                  (guard (s14-slow-projected-control-guard ',rootp))
                  (actual (s14-public-risen-term ',row))
                  (expected (s14-slow-projected-control-next ',rootp ',kind))
                  (bools *s14-cursor-slow-control-input-masks*) (proof ',proof)))
         :in-theory (union-theories '(s14-cursor-slow-control-inputs-known
                    (:e s14-slow-projected-control-guard) (:e s14-public-risen-term)
                    (:e s14-slow-projected-control-next) (:e s14-slow-direct-error)
                    (:e s14-snapshot-verified-proof) (:e svar-boolmasks-p))
                  (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(defmacro s14-prove-projected-slow-control (rootp kind index name)
  `(make-event (value (s14-slow-projected-control-certificate ',rootp ',kind
                         (nth ,index (s14-slow-projected-control-rows ',rootp ',kind)) ',name))))

(s14-prove-projected-slow-control t :busy 0 s14-root-clock-busy)
(s14-prove-projected-slow-control t :valid 0 s14-root-clock-valid)
(s14-prove-projected-slow-control t :iteration 0 s14-root-clock-iteration)
(s14-prove-projected-slow-control nil :busy 0 s14-divider-clock-busy)
(s14-prove-projected-slow-control nil :valid 0 s14-divider-clock-valid)
(s14-prove-projected-slow-control nil :iteration 0 s14-divider-clock-iteration)

