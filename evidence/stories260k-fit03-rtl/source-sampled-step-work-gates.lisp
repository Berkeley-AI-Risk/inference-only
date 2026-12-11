(in-package "SV")
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-clear-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defconst *s03-step-launch-quiet-paths*
  (list* "clear" "core_busy" "sample_busy" '("sampler" . "phase")
         *s03-cleared-observed-work-paths*))

(local (defconst *s03-step-launch-guard* (car (s03-work-low-equations '("start")))))
(local (defconst *s03-step-launch-quiet-expressions* (s03-work-low-equations *s03-step-launch-quiet-paths*)))
(local (defconst *s03-step-launch-quiet-conflict*
  (s03-command-with-nonzero-observation *s03-step-launch-guard* *s03-step-launch-quiet-expressions*)))

(local (make-event
  (s260-lrat-equality-event '*s03-step-launch-quiet-certificate* *s03-step-launch-quiet-conflict* 0)))

(local (defthmd s03-the-step-launch-conflict-is-checked-on-the-actual-source-probes
  (and (s03-known-measured-paths-p '("start") *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-step-launch-quiet-paths* *s03-work-probe-equations*)
       (equal (len *s03-step-launch-quiet-expressions*) (len *s03-step-launch-quiet-paths*))
       (s260-checked-equality-p *s03-step-launch-quiet-conflict* 0 *s03-step-launch-quiet-certificate*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-single-observed-start-pin-is-the-compiled-launch-guard
  (equal (s260-pin "start" (mv-nth 1 (s03-work-edge env)))
         (svex-eval *s03-step-launch-guard* env))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("start"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-an-accepted-step-launch-has-no-pre-edge-core-sampler-or-tape-work
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (equal (s260-pin "start" pre) 1)
      (equal (s03-measured-paths *s03-step-launch-quiet-paths* pre)
             (repeat (len *s03-step-launch-quiet-paths*) 0))))
  :hints (("Goal"
           :use (s03-the-step-launch-conflict-is-checked-on-the-actual-source-probes
                 s03-the-single-observed-start-pin-is-the-compiled-launch-guard
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-step-launch-quiet-paths*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-step-launch-guard*) (checks *s03-step-launch-quiet-expressions*)
                            (proof *s03-step-launch-quiet-certificate*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-command-with-nonzero-observation)
                                        (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
