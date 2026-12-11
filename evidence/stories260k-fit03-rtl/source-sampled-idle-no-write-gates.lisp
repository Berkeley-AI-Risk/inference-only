(in-package "SV")
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-idle-no-write-guard-paths*
  '("core_busy" "sample_busy" "append_ok" "done")))
(local (defconst *s03-idle-no-write-check-paths*
  '("score_write" ("sampler" . "phase") ("tape_ram" . "CEA"))))
(local (defconst *s03-idle-no-write-guards*
  (s03-work-low-equations *s03-idle-no-write-guard-paths*)))
(local (defconst *s03-idle-no-write-checks*
  (s03-work-low-equations *s03-idle-no-write-check-paths*)))
(local (defconst *s03-idle-no-write-guard*
  (svex-call 'bitand (list 1 (s03-all-zero-expression *s03-idle-no-write-guards*)))))
(local (defconst *s03-idle-no-write-conflict*
  (s03-command-with-nonzero-observation *s03-idle-no-write-guard* *s03-idle-no-write-checks*)))

(local (make-event
  (s260-lrat-equality-event '*s03-idle-no-write-proof* *s03-idle-no-write-conflict* 0)))

(local (defthmd s03-the-all-zero-guard-requires-defined-zero-on-every-input
  (equal (svex-eval (s03-all-zero-expression guards) env)
         (if (equal (svexlist-eval guards env) (repeat (len guards) 0)) -1 0))
  :hints (("Goal" :induct (len guards)
           :in-theory (e/d (s03-all-zero-expression svex-eval-of-svex-call svex-apply
                            svexlist-eval svex-eval-of-quoted len repeat 4vec-===
                            bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))))))

(local (defthmd s03-the-measured-idle-guard-checks-four-defined-zero-contacts
  (implies (equal (svexlist-eval *s03-idle-no-write-guards* env) '(0 0 0 0))
    (equal (svex-eval *s03-idle-no-write-guard* env) 1))
  :hints (("Goal"
           :use ((:instance s03-the-all-zero-guard-requires-defined-zero-on-every-input
                            (guards *s03-idle-no-write-guards*)))
           :expand ((svex-eval *s03-idle-no-write-guard* env))
           :in-theory (e/d (svex-eval-of-svex-call svex-apply svexlist-eval-of-cons
                            svexlist-eval-nil svex-eval-of-quoted 4vec-bitand 3vec-bitand)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-idle-no-write-has-a-checked-constraint-on-the-compiled-source
  (and (s03-known-measured-paths-p *s03-idle-no-write-guard-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-idle-no-write-check-paths* *s03-work-probe-equations*)
       (equal (len *s03-idle-no-write-checks*) 3)
       (s260-checked-equality-p *s03-idle-no-write-conflict* 0 *s03-idle-no-write-proof*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-parked-clock-without-an-append-or-completion-has-no-score-or-tape-write
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (and (equal (s260-pin "core_busy" pre) 0) (equal (s260-pin "sample_busy" pre) 0)
                  (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "done" pre) 0))
      (and (equal (s260-pin "score_write" pre) 0) (equal (s260-pin '("sampler" . "phase") pre) 0)
           (equal (s260-pin '("tape_ram" . "CEA") pre) 0))))
  :hints (("Goal"
           :use (s03-idle-no-write-has-a-checked-constraint-on-the-compiled-source
                 s03-the-measured-idle-guard-checks-four-defined-zero-contacts
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-idle-no-write-guard-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-idle-no-write-check-paths*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-idle-no-write-guard*) (checks *s03-idle-no-write-checks*)
                            (proof *s03-idle-no-write-proof*)))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e s03-work-low-equations) (:e s03-command-with-nonzero-observation)
                                        (:e len) (:e repeat) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
