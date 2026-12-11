(in-package "SV")
(include-book "source-core-standalone-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(defund s03-standalone-core-state-keys ()
  (svex-alist-keys (s03-core-actual-shared-table t t)))

(defconst *s03-standalone-core-live-input-keys*
  '("cancel" "clk" "first_pos" "last_pos" "rst_n" "start" "tape_data" "weight_rom"))

(defund s03-standalone-core-fixed-memory-keys ()
  (set-difference-equal
   (svexlist-vars (s03-closed-standalone-next-words t))
   (append (s03-standalone-core-state-keys) *s03-standalone-core-live-input-keys*)))

(defthm stories260k-fit03-both-pre-head-core-transition-inputs-come-from-the-same-saved-ports-and-fixed-memory
  (and (equal (len (s03-standalone-core-state-keys)) 1759)
       (equal (len (s03-standalone-core-fixed-memory-keys)) 196)
       (equal (s03-standalone-core-state-keys) (svex-alist-keys (s03-core-actual-shared-table nil t)))
       (equal (svexlist-vars (s03-closed-standalone-next-words t))
              (svexlist-vars (s03-closed-standalone-next-words nil)))
       (subsetp-equal (svarlist-fix (svexlist-vars (s03-closed-standalone-next-words t)))
         (svarlist-fix (append (s03-standalone-core-state-keys)
                          (append *s03-standalone-core-live-input-keys* (s03-standalone-core-fixed-memory-keys))))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-standalone-core-state-keys) (:e s03-standalone-core-fixed-memory-keys)
                                        (:e s03-core-actual-shared-table) (:e s03-closed-standalone-next-words)
                                        (:e svex-alist-keys) (:e svexlist-vars) (:e subsetp-equal)
                                        (:e append) (:e len) (:e equal) (:e svarlist-fix))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-agreement-on-the-bound-core-variables-suffices
  (implies (and (subsetp-equal (svarlist-fix used) (svarlist-fix bound))
                (svex-envs-agree bound a b))
    (svex-envs-agree used a b))
  :hints (("Goal" :use ((:instance svex-envs-agree-when-subset
                                  (vars bound) (vars2 used) (x a) (y b)))
           :in-theory (theory 'minimal-theory)))))

(defthm stories260k-fit03-matching-saved-core-words-and-live-and-fixed-inputs-give-the-same-pre-head-state-transition
  (let ((pc (svex-env-lookup *s03-old-core-pc-key* sampled)))
    (implies (and (natp pc) (< pc 99)
                  (svex-envs-agree (s03-standalone-core-state-keys) sampled greedy)
                  (svex-envs-agree *s03-standalone-core-live-input-keys* sampled greedy)
                  (svex-envs-agree (s03-standalone-core-fixed-memory-keys) sampled greedy))
      (equal (svexlist-eval (s03-closed-standalone-next-words t) sampled)
             (svexlist-eval (s03-closed-standalone-next-words nil) greedy))))
  :hints (("Goal"
           :use (stories260k-fit03-both-pre-head-core-transition-inputs-come-from-the-same-saved-ports-and-fixed-memory
                 (:instance stories260k-fit03-both-standalone-source-cores-have-identical-next-words-before-the-final-logit-block
                            (env sampled))
                 (:instance s03-agreement-on-the-bound-core-variables-suffices
                            (used (svexlist-vars (s03-closed-standalone-next-words t)))
                            (bound (append (s03-standalone-core-state-keys)
                                     (append *s03-standalone-core-live-input-keys* (s03-standalone-core-fixed-memory-keys))))
                            (a sampled) (b greedy))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-closed-standalone-next-words nil)) (env1 sampled) (env2 greedy)))
           :in-theory (union-theories '(svex-envs-agree-of-append) (theory 'minimal-theory))))
  :rule-classes nil)
