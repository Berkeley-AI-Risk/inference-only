(in-package "SV")
(include-book "source-pre-head-numbered-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-numbered-rotary-site-operand-selects-the-measured-sine-or-cosine-port
  (b* ((site (s03-rotary-site-operand pc))
       (arg (car site))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (selected (if (eq (cadr site) :sin) "sin_q" "cos_q")))
    (implies site
      (and (natp pc) (< pc 98) (natp arg) (< arg 4) (< arg (len operands))
           (equal (svex-eval (s14-operand-expression (nth arg operands)) (s03-pre-head-operand-bindings pre))
                  (4vec-concat 64 (4vec-sign-ext 16 (s03-head-contact selected pre)) 0)))))
  :hints (("Goal"
           :in-theory (e/d (s03-rotary-site-operand s03-pre-head-operand-bindings s03-measured-paths s03-head-contact
                            (:e s14-operand-expression) (:e s260-operand-sources) (:e s260-operand-paths)
                            svex-eval svex-apply svex-env-lookup)
                           (4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (defthmd s03-sign-extension-of-the-fitted-rotary-word-preserves-the-reference-integer
  (implies (signed-byte-p 16 word)
    (equal (4vec-concat 64 (4vec-sign-ext 16 (loghead 16 word)) 0) (loghead 64 word)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(defthmd s03-the-numbered-rotary-issue-port-sign-extends-the-fetched-reference-word
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (pc (s03-head-contact "pc" pre))
       (site (s03-rotary-site-operand pc)))
    (implies (and site (signed-byte-p 16 word)
                  (equal (s03-head-contact "sin_q" pre) (loghead 16 word))
                  (equal (s03-head-contact "cos_q" pre) (loghead 16 word)))
      (equal (nth (car site) (s03-measured-paths (s260-operand-outputs) pre)) (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance s03-the-numbered-rotary-site-operand-selects-the-measured-sine-or-cosine-port
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template
                            (arg (car (s03-rotary-site-operand (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))))
                 s03-sign-extension-of-the-fitted-rotary-word-preserves-the-reference-integer)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
