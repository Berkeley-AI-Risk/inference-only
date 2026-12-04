(in-package "SV")
(include-book "service-mode" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svex/env-ops" :dir :system)
; Encode precisely the cut already consumed by the public owner history.
(defun s14-public-word-from-mode-env (fields env)
 (if (endp fields) 0
   (logapp (cadar fields) (ifix (svex-env-lookup (caar fields) env))
           (s14-public-word-from-mode-env (cdr fields) env))))
(defun s14-public-mode-cut-known-p (fields env)
 (if (endp fields) t
   (and (natp (cadar fields)) (svar-p (caar fields))
        (unsigned-byte-p (cadar fields) (svex-env-lookup (caar fields) env))
        (s14-public-mode-cut-known-p (cdr fields) env))))
(defthmd s14-public-recover-all-packed-cut-inputs
 (implies (s14-public-mode-cut-known-p fields env)
  (equal (s14-mode-cut fields (s14-public-word-from-mode-env fields env))
         (svex-env-extract (strip-cars fields) env)))
 :hints (("Goal" :induct (s14-public-word-from-mode-env fields env)
     :in-theory (enable s14-public-mode-cut-known-p s14-mode-cut s14-public-word-from-mode-env
                        svex-env-extract svex-env-extract-aux strip-cars))))
(defun s14-public-vals-by-name (keys env)
 (if (endp keys) nil (cons (svex-env-lookup (car keys) env) (s14-public-vals-by-name (cdr keys) env))))
(local (defthmd s14-public-name-vals-are-extracted
 (implies (svarlist-p keys)
   (equal (pairlis$ keys (s14-public-vals-by-name keys env)) (svex-env-extract keys env)))
 :hints (("Goal" :induct (s14-public-vals-by-name keys env)
    :in-theory (enable s14-public-vals-by-name svex-env-extract svex-env-extract-aux pairlis$ svarlist-p)))))
(defund s14-public-mode-state-from-env (env) (s14-public-vals-by-name *s14-mode-state-wires* env))
(defund s14-public-control-word-from-env (env) (s14-public-word-from-mode-env *s14-mode-free-wires* env))
(defund s14-public-combined-mode-vocabulary ()
 (append *s14-mode-state-wires* (strip-cars *s14-mode-free-wires*)))
(local (defthmd s14-public-agree-on-mode-terms
 (svex-envs-agree (s14-public-combined-mode-vocabulary) env
       (append (svex-env-extract *s14-mode-state-wires* env)
               (svex-env-extract (strip-cars *s14-mode-free-wires*) env)))
 :hints (("Goal" :in-theory (e/d (s14-public-combined-mode-vocabulary svex-envs-agree)
      (svex-env-lookup svex-env-extract)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd s14-public-agree-on-all-source-equation-vars
 (svex-envs-agree (svexlist-vars *s14-mode-equations*) env
       (append (svex-env-extract *s14-mode-state-wires* env)
               (svex-env-extract (strip-cars *s14-mode-free-wires*) env)))
 :hints (("Goal" :in-theory (e/d (svex-envs-agree) (svex-env-lookup svex-env-extract))
          :do-not '(preprocess) :do-not-induct t))))
(defthmd s14-public-observe-original-mode-row-with-packed-prior-cut
 (implies (s14-public-mode-cut-known-p *s14-mode-free-wires* env)
  (equal (svexlist-eval *s14-mode-equations* env)
       (s14-mode-row (s14-public-mode-state-from-env env) (s14-public-control-word-from-env env))))
 :hints (("Goal" :use ((:instance svexlist-eval-when-envs-agree
    (x *s14-mode-equations*) (env1 env)
    (env2 (append (svex-env-extract *s14-mode-state-wires* env)
                  (svex-env-extract (strip-cars *s14-mode-free-wires*) env))))
   (:instance s14-public-agree-on-all-source-equation-vars))
   :in-theory (union-theories '(s14-public-agree-on-all-source-equation-vars s14-mode-row
        s14-public-mode-state-from-env s14-public-control-word-from-env
        s14-public-recover-all-packed-cut-inputs s14-public-name-vals-are-extracted
        (:e svarlist-p) (:e strip-cars) (:e s14-public-combined-mode-vocabulary) (:e svexlist-vars)
        (:e subsetp-equal) (:e svarlist-fix)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
