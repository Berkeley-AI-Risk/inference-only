(in-package "SV")
(include-book "native-parser-view" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-clear-permit" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthm s14-front-environment-lookup-of-binding
   (equal (svex-env-lookup key (cons (cons name word) env))
          (if (and (svar-p name) (equal (svar-fix key) name))
              (4vec-fix word)
            (svex-env-lookup key env)))
   :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(defund s14-native-front-view (registers)
  (list (s14-fitted-receiver-view registers)
        (s14-native-parser-view registers)))

(defund s14-native-front-sample (rst rx env)
  (list rst rx
        (svex-env-lookup "sending" env)
        (svex-env-lookup "busy" env)
        (svex-env-lookup "done" env)
        (svex-env-lookup "length" env)))

(local
 (defthmd s14-parser-projects-the-packed-front-environment
   (let* ((source (s14-native-parser-source-inputs env))
          (front (s14-native-front-view env))
          (sample (s14-native-front-sample (svex-env-lookup "rst_n" source) rx source)))
     (svex-envs-agree *s14-parser-inputs* source (s14-front-env front sample)))
   :hints (("Goal" :in-theory
      (enable s14-native-parser-source-inputs s14-native-front-view
              s14-native-front-sample s14-fitted-receiver-view s14-native-parser-view
              s14-public-read-fields s14-public-previous-term s14-front-env
              s14-parser-env svex-envs-agree
              svex-env-lookup-of-svex-alist-eval s14-front-environment-lookup-of-binding)
      :do-not-induct t))))

(local
 (defthmd s14-parser-reference-forms-depend-only-on-packed-front-fields
   (implies (svex-envs-agree *s14-parser-inputs* from to)
     (and (equal (svexlist-eval *s14-parser-eqs* from)
                 (svexlist-eval *s14-parser-eqs* to))
          (equal (svex-eval *s14-clear-eq* from)
                 (svex-eval *s14-clear-eq* to))))
   :hints (("Goal" :use
            ((:instance svex-envs-agree-when-subset
              (vars *s14-parser-inputs*) (vars2 (svexlist-vars *s14-parser-eqs*)) (x from) (y to))
             (:instance svex-envs-agree-when-subset
              (vars *s14-parser-inputs*) (vars2 (svex-vars *s14-clear-eq*)) (x from) (y to))
             (:instance svexlist-eval-when-envs-agree (x *s14-parser-eqs*) (env1 from) (env2 to))
             (:instance svex-eval-when-envs-agree (x *s14-clear-eq*) (env1 from) (env2 to)))
            :in-theory (union-theories '((:e svexlist-vars) (:e svex-vars)
                        (:e svarlist-fix) (:e subsetp-equal))
                       (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-unpack-a-five-word-list
   (implies (and (true-listp words) (equal (len words) 5))
     (equal (list (nth 0 words) (nth 1 words) (nth 2 words)
                  (nth 3 words) (nth 4 words))
            words))
   :hints (("Goal"
            :in-theory (enable len nth true-listp)
            :expand ((len words) (len (cdr words)) (len (cddr words))
                     (len (cdddr words)) (len (cddddr words)) (len (cdr (cddddr words))))
            :do-not-induct t))))

(local
 (defthm s14-source-expression-list-evaluation-is-a-true-list
   (true-listp (svexlist-eval terms env))
   :hints (("Goal" :induct (len terms)
            :in-theory (enable svexlist-eval true-listp len)))))

(local
 (defthmd s14-five-source-parser-words-are-their-own-list
   (equal (list (nth 0 (svexlist-eval *s14-parser-eqs* env))
                (nth 1 (svexlist-eval *s14-parser-eqs* env))
                (nth 2 (svexlist-eval *s14-parser-eqs* env))
                (nth 3 (svexlist-eval *s14-parser-eqs* env))
                (nth 4 (svexlist-eval *s14-parser-eqs* env)))
          (svexlist-eval *s14-parser-eqs* env))
   :hints (("Goal"
            :use ((:instance s14-unpack-a-five-word-list
                              (words (svexlist-eval *s14-parser-eqs* env))))
            :in-theory (union-theories '(len-of-svexlist-eval s14-source-expression-list-evaluation-is-a-true-list (:e len))
                                       (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-native-source-reset-is-the-sampled-reset
   (implies (bitp rst)
     (equal (svex-env-lookup "rst_n"
                  (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))
            rst))
   :hints (("Goal" :in-theory
            (union-theories '(s14-native-parser-source-inputs s14-public-native-base
                                s14-public-base-env (:e s14-public-parser-sources)
                                (:e svex-lookup) svex-env-lookup-of-svex-alist-eval
                                svex-eval (:e svex-kind) (:e svex-var->name)
                                svex-env-fastlookup svex-env-lookup hons-get acl2::hons-assoc-equal-of-cons
                                bitp 4vec-fix 4vec-p car-cons cdr-cons
                                (:e svar-fix) (:e svar-p) (:e equal))
                           (theory 'minimal-theory))
            :do-not-induct t))))

(local
 (defthmd s14-native-parser-environment-support
   (implies (bitp rst)
     (let* ((base (s14-public-native-base rst rx prior))
            (source (s14-native-parser-source-inputs base))
            (front (s14-native-front-view base))
            (sample (s14-native-front-sample rst rx source)))
       (and (equal (svexlist-eval *s14-parser-eqs* source)
                   (svexlist-eval *s14-parser-eqs* (s14-front-env front sample)))
            (equal (svex-eval *s14-clear-eq* source)
                   (svex-eval *s14-clear-eq* (s14-front-env front sample))))))
   :hints (("Goal" :use (s14-native-source-reset-is-the-sampled-reset
               (:instance s14-parser-projects-the-packed-front-environment
                  (env (s14-public-native-base rst rx prior)))
               (:instance s14-parser-reference-forms-depend-only-on-packed-front-fields
                  (from (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))
                  (to (s14-front-env (s14-native-front-view (s14-public-native-base rst rx prior))
                       (s14-native-front-sample rst rx
                           (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))))))
            :in-theory (theory 'minimal-theory) :do-not-induct t))))

(local
 (defthmd s14-evaluation-of-one-bit-complement
   (equal (svex-eval (svex-call 'concat (list 1 (svex-call 'bitnot (list term)) 0)) env)
          (4vec-concat 1 (4vec-bitnot (svex-eval term env)) 0))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)
            :do-not-induct t))))

(local
 (defthmd s14-source-evaluation-through-a-low-bit-complement
   (equal (svex-eval
           (s14-public-limit-term 1
             (svex-call 'bitnot (list (svex-subst x sources)))) env)
          (4vec-concat 1 (4vec-bitnot
            (svex-eval x (svex-alist-eval sources env))) 0))
   :hints (("Goal"
     :use ((:instance s14-evaluation-of-one-bit-complement (term (svex-subst x sources))))
     :in-theory (union-theories '(s14-public-limit-term svex-eval-of-svex-subst)
                                (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-actual-clear-permit-uses-the-parser-source-environment
   (implies (svex-env-boolmasks-ok (s14-public-native-base rst rx prior) *s14-public-parser-masks*)
     (equal (svex-env-lookup "chip/service/n216_7"
                            (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
            (4vec-concat 1 (4vec-bitnot
              (svex-eval *s14-clear-eq*
                (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))) 0)))
   :hints (("Goal" :use (s14-actual-native-permit-follows-the-source-clear-parser
                    (:instance s14-source-evaluation-through-a-low-bit-complement
                     (x *s14-clear-eq*) (sources (s14-public-parser-sources))
                     (env (s14-public-native-base rst rx prior))))
             :in-theory
             (union-theories '(s14-source-clear-permit-before s14-native-parser-source-inputs
                   svex-rewrite-top-correct)
               (theory 'minimal-theory))
             :do-not-induct t))))

(defthmd s14-fitted-frontend-is-the-source-frontend-on-the-sampled-clock
  (let* ((base (s14-public-native-base rst rx prior))
         (source (s14-native-parser-source-inputs base))
         (front (s14-native-front-view base))
         (sample (s14-native-front-sample rst rx source))
         (expected (s14-clear-step front sample)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-fitted-receiver-known prior rst rx)
                  (svex-env-boolmasks-ok base *s14-public-parser-masks*))
      (and (equal (s14-native-front-view (s14-public-native-high prior rst rx))
                  (cadr expected))
           (equal (svex-env-lookup "chip/service/n216_7"
                                  (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
                  (4vec-concat 1 (4vec-bitnot (car expected)) 0)))))
  :hints (("Goal"
    :use (s14-native-parser-environment-support
          s14-native-parser-next-state-is-the-five-source-words
          s14-fitted-receiver-matches-every-source-field-on-one-clock
          s14-actual-clear-permit-uses-the-parser-source-environment
          (:instance s14-five-source-parser-words-are-their-own-list
             (env (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))))
    :in-theory
     (union-theories '(s14-native-front-view s14-native-front-sample
                       s14-native-parser-predicted-state s14-clear-step
                       car-cons cdr-cons (:e nth) (:e zp) nth (:e binary-+))
                    (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-fitted-frontend-matches-serial-m1-on-the-sampled-clock
  (let* ((base (s14-public-native-base rst rx prior))
         (front (s14-native-front-view base))
         (sample (s14-native-front-sample rst rx (s14-native-parser-source-inputs base)))
         (after (s14-native-front-view (s14-public-native-high prior rst rx)))
         (reference (s14-ref-clear-step (s14-front-view front) sample)))
    (implies (and (s14-control-samplep sample)
                  (s14-frontp front)
                  (bitp rst) (bitp rx)
                  (s14-fitted-receiver-known prior rst rx)
                  (svex-env-boolmasks-ok base *s14-public-parser-masks*))
       (and (s14-frontp after)
            (equal (s14-front-view after) (cadr reference))
            (equal (svex-env-lookup "chip/service/n216_7"
                          (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
                   (4vec-concat 1 (4vec-bitnot (car reference)) 0)))))
  :hints (("Goal"
    :use (s14-fitted-frontend-is-the-source-frontend-on-the-sampled-clock
          (:instance s14-serial-clear-one-clock
              (s (s14-native-front-view (s14-public-native-base rst rx prior)))
              (i (s14-native-front-sample rst rx
                    (s14-native-parser-source-inputs (s14-public-native-base rst rx prior)))))
          (:instance s14-front-step-projections
              (s (s14-native-front-view (s14-public-native-base rst rx prior)))
              (i (s14-native-front-sample rst rx
                    (s14-native-parser-source-inputs (s14-public-native-base rst rx prior))))))
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))
