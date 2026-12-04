(in-package "SV")
(include-book "native-slow-clock-public-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-iterative-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-fitted-slow-control-view (rootp regs)
  (list
    (svex-eval (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :busy))) regs)
    (svex-eval (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :valid))) regs)
    (svex-eval (s14-public-previous-term (car (s14-slow-projected-control-rows rootp :iteration))) regs)))

(defund s14-fitted-slow-control-expectation (rootp env)
  (list (svex-eval (s14-slow-projected-control-next rootp :busy) env)
        (svex-eval (s14-slow-projected-control-next rootp :valid) env)
        (svex-eval (s14-slow-projected-control-next rootp :iteration) env)))

(defun s14-projected-slow-control-on-actual-clock-event (rootp name)
  (declare (xargs :mode :program))
  (let ((busy (car (s14-slow-projected-control-rows rootp :busy)))
        (valid (car (s14-slow-projected-control-rows rootp :valid)))
        (iteration (car (s14-slow-projected-control-rows rootp :iteration)))
        (lemmas (if rootp '(s14-root-clock-busy s14-root-clock-valid s14-root-clock-iteration)
                         '(s14-divider-clock-busy s14-divider-clock-valid s14-divider-clock-iteration))))
   `(defthmd ,name
       (let ((env (s14-public-native-base rst rx prior)))
         (implies (and (bitp rst) (bitp rx)
                       (s14-cursor-slow-control-inputs-known env)
                       (equal (svex-eval (s14-slow-projected-control-guard ',rootp) env) 1))
            (equal (s14-fitted-slow-control-view ',rootp (s14-public-native-high prior rst rx))
                   (s14-fitted-slow-control-expectation ',rootp env))))
       :hints (("Goal"
         :use (,@(loop$ for lemma in lemmas
                       collect (list :instance lemma '(env (s14-public-native-base rst rx prior))))
              (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor (row ',busy))
              (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor (row ',valid))
              (:instance s14-fitted-iterative-register-word-is-read-from-the-actual-successor (row ',iteration)))
         :in-theory (union-theories '(s14-fitted-slow-control-view s14-fitted-slow-control-expectation
                      (:e s14-slow-projected-control-rows) (:e member-equal) (:e car) car-cons cdr-cons)
                    (theory 'minimal-theory))
         :do-not '(preprocess) :do-not-induct t)))))

(make-event (value (s14-projected-slow-control-on-actual-clock-event
                     t 's14-actual-root-successor-is-the-fitted-control-clock)))
(make-event (value (s14-projected-slow-control-on-actual-clock-event
                     nil 's14-actual-divider-successor-is-the-fitted-control-clock)))
