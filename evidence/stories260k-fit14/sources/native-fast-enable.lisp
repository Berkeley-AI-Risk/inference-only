(in-package "SV")
(include-book "native-fast-enable-refutations" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s14-arithmetic-conjoin-one-value
  (implies (and (bitp (svex-eval x env)) (bitp (svex-eval y env)))
    (equal (svex-eval (svex-call 'bitand (list x y)) env)
           (if (and (equal (svex-eval x env) 1) (equal (svex-eval y env) 1)) 1 0)))
  :hints (("Goal" :in-theory (enable bitp svex-eval svexlist-eval svex-apply 4vec-bitand)))))

(defthmd s14-arithmetic-live-uses-the-fitted-phase-contacts
  (equal (svex-eval (s14-arithmetic-live-at pc age) env)
         (if (and (equal (svex-eval (s14-arithmetic-source-word "pc") env) (svex-eval pc env))
                  (equal (svex-eval (s14-arithmetic-source-word "age") env) (svex-eval age env))
                  (equal (svex-eval (s14-arithmetic-source-word "busy") env) 1)
                  (equal (svex-eval (s14-arithmetic-source-word "fault") env) 0)
                  (equal (svex-eval (s14-arithmetic-source-word "rst") env) 1)
                  (equal (svex-eval (s14-arithmetic-source-word "permit") env) 1))
             1 0))
  :hints (("Goal" :in-theory (union-theories
        '(s14-arithmetic-live-at s14-arithmetic-and s14-arithmetic-eval-case-equal
          s14-arithmetic-conjoin-one-value bitp svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val)
          car-cons cdr-cons (:e endp))
        (theory 'minimal-theory)))))

(local (defthmd s14-fast-enable-miter-reads-the-selected-age
  (implies (and (member-equal age '(2 3 4 5 6))
                (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1))
    (equal (svex-eval (s14-fast-enable-next-age-choice pc 2) env)
           (svex-eval (s14-public-bit-difference (s14-fast-formal-word "formal/simple-issue-enable")
                                                 (if (equal age 2) (logmask 64) 0)) env)))
  :hints (("Goal" :cases ((equal age 2) (equal age 3) (equal age 4) (equal age 5))
    :expand ((s14-fast-enable-next-age-choice pc 2) (s14-fast-enable-next-age-choice pc 3)
             (s14-fast-enable-next-age-choice pc 4) (s14-fast-enable-next-age-choice pc 5)
             (s14-fast-enable-next-age-choice pc 6) (s14-fast-enable-next-age-choice pc 7))
    :in-theory (union-theories '(s14-arithmetic-eval-case-select
        s14-arithmetic-live-uses-the-fitted-phase-contacts bitp member-equal svex-eval-of-quoted
        (:e natp) (:e <) (:e binary-+) (:e svex-kind) (:e svex-quote->val)
        (:e logmask) car-cons cdr-cons (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fast-capture-only-at-age-two-otherwise-hold-before-writeback
  (implies (and (member-equal pc *s14-fast-certified-sites*)
                (member-equal age '(2 3 4 5 6))
                (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1))
    (equal (svex-eval (s14-fast-formal-word "formal/simple-issue-enable") env)
           (if (equal age 2) (logmask 64) 0)))
  :hints (("Goal"
    :use (s14-fast-fitted-enable-miter-is-zero-on-every-state s14-fast-enable-miter-reads-the-selected-age)
    :in-theory (union-theories '(s14-public-bit-difference-means-unequal
        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val) (:e equal) (:e logmask))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
