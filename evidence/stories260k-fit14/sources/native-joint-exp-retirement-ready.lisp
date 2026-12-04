; Use the preserved physical EXP flags and table word at the real issue edge.
(in-package "SV")

(include-book "native-joint-arithmetic-readiness" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-reached-short-windows" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-retirement-exp-compares-the-binary-response
   (implies (and (integerp (svex-eval a env)) (integerp (svex-eval b env)))
     (equal (svex-eval (m5d-vg-test '< a b) env)
            (if (< (svex-eval a env) (svex-eval b env)) 1 0)))
   :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval
                     svex-apply 4vec-< 2vec-p 2vec->val 4vec->upper 4vec->lower
                     4vec-concat bool->vec)))))

(defthmd s14-valid-physical-exp-returns-pass-the-sampled-writeback-guard
  (implies (and (bitp rx)
                (equal (svex-eval (m5d-vg-status-bit "exp_valid") prior) 1)
                (s14-exp-physical-response-range-safe prior))
    (s14-reached-short-exp-return-p prior rx))
  :hints (("Goal"
    :use ((:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (field "exp_valid"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (field "exp_range"))
          (:instance s14-real-exp-valid-range-and-endpoint-flags-use-the-same-register-with-either-next-pin
            (rst 1) (field "endpoint_select_q"))
          (:instance s14-real-exp-response-word-is-identical-with-either-following-pin (rst 1)))
    :in-theory (union-theories '(s14-exp-physical-response-range-safe s14-reached-short-exp-return-p
          s14-retirement-exp-compares-the-binary-response posp
          svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          (:e member-equal) (:e equal) (:e integerp) (:e bitp) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-original-lookup-issue-supplies-the-physical-exp-return
  (implies (and (bitp rx) (consp (acl2::tp-get :plan ref))
                (equal (acl2::tp-get :age ref) 2)
                (equal (caar (acl2::s14-cold-current-decode ref)) :lut)
                (s14-joined-arithmetic-state-p prior ref))
    (s14-reached-short-exp-return-p prior rx))
  :hints (("Goal"
    :use s14-valid-physical-exp-returns-pass-the-sampled-writeback-guard
    :in-theory (union-theories '(s14-joined-arithmetic-state-p
          s14-live-original-lookup-response-valid-p (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
