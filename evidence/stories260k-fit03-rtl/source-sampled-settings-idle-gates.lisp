(in-package "SV")
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-settings-quiet-work-paths*
  '("clear" "done" "score_write" ("sampler" . "phase") ("tape_ram" . "CEA"))))
(local (defconst *s03-settings-guard-expression* (car (s03-work-low-equations '("seed_write")))))
(local (defconst *s03-settings-quiet-work-expressions* (s03-work-low-equations *s03-settings-quiet-work-paths*)))
(local (defconst *s03-settings-work-conflict-expression*
  (s03-command-with-nonzero-observation *s03-settings-guard-expression* *s03-settings-quiet-work-expressions*)))

(local (make-event
  (s260-lrat-equality-event '*s03-settings-work-conflict-certificate* *s03-settings-work-conflict-expression* 0)))

(local (defthmd s03-settings-has-checked-quiet-work-constraints-on-the-compiled-source
  (and (s03-known-measured-paths-p '("seed_write") *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-settings-quiet-work-paths* *s03-work-probe-equations*)
       (equal (len *s03-settings-quiet-work-expressions*) 5)
       (s260-checked-equality-p *s03-settings-work-conflict-expression* 0 *s03-settings-work-conflict-certificate*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-accepted-physical-settings-clock-has-no-clear-tape-or-sampler-work
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (equal (s260-pin "seed_write" pre) 1)
      (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "done" pre) 0)
           (equal (s260-pin "score_write" pre) 0) (equal (s260-pin '("sampler" . "phase") pre) 0)
           (equal (s260-pin '("tape_ram" . "CEA") pre) 0))))
  :hints (("Goal"
           :use (s03-settings-has-checked-quiet-work-constraints-on-the-compiled-source
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("seed_write")))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-settings-quiet-work-paths*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-settings-guard-expression*) (checks *s03-settings-quiet-work-expressions*)
                            (proof *s03-settings-work-conflict-certificate*)))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-work-low-equations) (:e s03-command-with-nonzero-observation)
                                        (:e len) (:e repeat) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
