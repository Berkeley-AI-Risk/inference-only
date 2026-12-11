(in-package "SV")
(include-book "source-edge-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-reset-quiet-contacts*
  '("append_ok" "start" "seed_write" "respond" "done" "score_write"
    ("core" . "live") ("core" . "store") ("tape_ram" . "CEA") ("tape_ram" . "CEB")))

(defconst *s03-reset-quiet-equations*
  (svexlist-rewrite-top
   (svexlist-compose (s03-service-low-equations *s03-reset-quiet-contacts*)
                     '(("rst_n" . 0)))))

(defthmd s03-reset-contact-equations-are-zero
  (equal (svexlist-eval *s03-reset-quiet-equations* env)
         '(0 0 0 0 0 0 0 0 0 0))
  :hints (("Goal" :use ((:instance s03-four-state-list-equal-denotes
                                    (xs *s03-reset-quiet-equations*)
                                    (ys '(0 0 0 0 0 0 0 0 0 0))))
           :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e 4vec-fix) svexlist-eval
                                       svex-eval svex-kind svex-quote->val)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-specialize-low-reset
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("rst_n" . 0)))) env)
         (svexlist-eval xs (acons "rst_n" 0 env)))
  :hints (("Goal" :in-theory (enable svex-alist-eval)))))

(local (defthmd s03-reset-low-contact-evaluation
  (equal (svexlist-eval (s03-service-low-equations *s03-reset-quiet-contacts*)
                        (acons "rst_n" 0 env))
         '(0 0 0 0 0 0 0 0 0 0))
  :hints (("Goal"
           :use (s03-reset-contact-equations-are-zero
                 (:instance s03-specialize-low-reset
                            (xs (s03-service-low-equations *s03-reset-quiet-contacts*))))
           :in-theory (union-theories '((:e s03-service-low-equations) (:e svexlist-compose)
                                       (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-source-service-reset-suppresses-command-score-and-tape-enables
  (implies (equal (car pins) 0)
           (equal (s03-measured-paths *s03-reset-quiet-contacts*
                                      (mv-nth 1 (s03-configured-source-edge prior pins common)))
                  '(0 0 0 0 0 0 0 0 0 0)))
  :hints (("Goal"
           :use ((:instance s03-low-equations-denote-the-pre-edge-source-probes
                            (paths *s03-reset-quiet-contacts*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-reset-low-contact-evaluation
                            (env (cdr (s03-source-edge-environment prior pins common)))))
           :in-theory (union-theories
                       '(s03-configured-source-edge s03-source-edge-environment acons
                          car-cons cdr-cons (:e s03-known-measured-paths-p))
                       (theory 'minimal-theory))))
  :rule-classes nil)
