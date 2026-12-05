(in-package "SV")
(include-book "fitted-machine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-composition" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun ts-machine-post-equation (name)
  (b* ((table (ts-machine-tables))
       (rhs (svex-lookup name (cadr table))))
    (s14-public-rising-form (or rhs (svex-quote (4vec-x))) (car table) (caddr table))))

(local (defthmd ts-static-parameters-are-an-environment
  (svex-env-p (caddr (ts-machine-tables)))
  :hints (("Goal" :in-theory (union-theories '((:e ts-machine-tables) (:e svex-env-p) (:e car) (:e cdr))
                                            (theory 'minimal-theory))))))

(local (defthmd ts-post-eval-of-missing-contact
  (equal (svex-eval (svex-quote (4vec-x)) env) (4vec-x))
  :hints (("Goal" :in-theory (enable svex-eval)))))

(defthmd ts-machine-post-equation-denotes-actual-observed-clock
  (implies (and (bitp reset) (bitp rx))
           (equal (svex-env-lookup name (mv-nth 2 (ts-machine-rise prior (list reset rx))))
                  (svex-eval (ts-machine-post-equation name)
                             (s14-public-base-env reset rx (caddr (ts-machine-tables)) prior))))
  :hints (("Goal"
           :use ((:instance s14-public-rising-form-meaning
                    (rst reset) (seq (car (ts-machine-tables))) (params (caddr (ts-machine-tables)))
                    (rhs (or (svex-lookup name (cadr (ts-machine-tables)))
                             (svex-quote (4vec-x))))))
           :in-theory (union-theories
              '(ts-machine-rise ts-machine-half-clock ts-machine-post-equation s14-public-base-env
                ts-static-parameters-are-an-environment svex-env-lookup-of-svex-alist-eval
                ts-post-eval-of-missing-contact car-cons cdr-cons mv-nth (:e mv-nth) (:e zp))
              (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
