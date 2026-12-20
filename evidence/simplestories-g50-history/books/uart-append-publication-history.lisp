(in-package "SV")

(include-book "uart-append-publication" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defthm fq468-g50-tape-publications-concatenate-at-the-shared-clock
  (implies (and (natp n) (natp m) (natp k))
           (equal (fq468-shell-tape-publications (+ n m) k envs outs)
                  (append (fq468-shell-tape-publications n k envs outs)
                          (fq468-shell-tape-publications m (+ k (* 2 n)) envs outs))))
  :hints (("Goal"
           :induct (fq468-shell-tape-publications n k envs outs)
           :in-theory (disable (tau-system) fq468-tape-pin fq468-shell-tape-write-token)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :expand ((fq468-shell-tape-publications (+ n m) k envs outs))
           :do-not-induct t)
          ("Subgoal *1/3"
           :expand ((fq468-shell-tape-publications (+ n m) k envs outs))
           :do-not-induct t))
  :rule-classes nil)
