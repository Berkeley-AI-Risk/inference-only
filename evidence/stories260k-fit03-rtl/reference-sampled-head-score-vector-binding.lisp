(in-package "ACL2")
(include-book "reference-sampled-head-clear-and-logits"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-running-a-reference-plan-prefix-then-the-suffix-is-the-concatenated-plan
  (equal (tp-run-plan (append prefix suffix) ram rom tape)
         (tp-run-plan suffix (tp-run-plan prefix ram rom tape) rom tape))
  :hints (("Goal"
           :induct (tp-run-plan prefix ram rom tape)
           :in-theory (e/d (tp-run-plan append) (tp-run-block tp-count))))))

(local (defthmd s03-the-six-sampled-head-blocks-are-exactly-normalization-clear-and-macs
  (equal (take 6 (tp-head pos))
         (append (tp-rms :final :x 64 0 pos)
                 (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos))))
  :hints (("Goal"
           :in-theory (enable tp-head tp-rms tp-block take nth
                              s03-reference-head-clear-block s03-reference-head-logit-block)
           :do-not-induct t))))

(defthmd s03-the-final-reference-score-vector-from-the-normalized-ram-is-the-staged-fresh-head-vector
  (equal (s03-reference-final-head-score-vector
           rom pos (tp-run-plan (tp-rms :final :x 64 0 pos) ram rom tape) tape)
         (ts-read-logits 512 (tp-run-plan (take 6 (tp-head pos)) ram rom tape) rom tape))
  :hints (("Goal"
           :use (s03-the-six-sampled-head-blocks-are-exactly-normalization-clear-and-macs
                 (:instance s03-running-a-reference-plan-prefix-then-the-suffix-is-the-concatenated-plan
                            (prefix (tp-rms :final :x 64 0 pos))
                            (suffix (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)))))
           :in-theory (union-theories '(s03-reference-final-head-score-vector) (theory 'minimal-theory))
           :do-not-induct t)))
