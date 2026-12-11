(in-package "ACL2")
(include-book "reference-sampled-active-dispatch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-cdf-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-fresh-evaluation-returns-one-token-and-the-exact-advanced-generator
  (equal (list (car (ts-fresh-sample rom tape rng)) (ts-advance rng))
         (ts-fresh-sample rom tape rng))
  :hints (("Goal"
           :in-theory (union-theories '(ts-fresh-sample ts-sample car-cons) (theory 'minimal-theory))))))

(defthmd s03-the-released-reference-commit-satisfies-the-fresh-evaluation-clause-when-the-last-crossing-selects-its-token
  (let* ((prefix (tp-get :prefix sampled))
       (mass (tp-get :row-data sampled))
       (target (tp-get :target sampled))
       (selected (tp-get :selected sampled))
       (token (if (ts-cdf-cross-p prefix mass target) 511 selected))
       (tape (tp-get :tape sampled))
       (rng (tp-get :rng sampled))
       (commit (mv-nth 2 (ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (tp-get :tx sampled)) (not (tp-get :plan sampled))
                  (not (s03-sampled-reference-receives-clear-p sampled))
                  (equal (tp-get :phase sampled) :cross) (equal (tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected)
                  (equal (car (ts-fresh-sample rom tape rng)) token))
      (and (equal commit (list tape rng token (ts-advance rng)))
           (equal (ts-fresh-sample rom (car commit) (cadr commit)) (cddr commit)))))
  :hints (("Goal"
           :use (s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
                 (:instance s03-active-released-reference-pin-clock-without-clear-emits-the-sampler-operations
                            (s sampled))
                 (:instance s03-a-fresh-evaluation-returns-one-token-and-the-exact-advanced-generator
                            (tape (tp-get :tape sampled)) (rng (tp-get :rng sampled))))
           :in-theory (union-theories '(mv-nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
