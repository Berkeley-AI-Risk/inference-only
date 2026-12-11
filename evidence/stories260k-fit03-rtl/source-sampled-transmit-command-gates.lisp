(in-package "SV")
(include-book "source-sampled-command-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-transmitting-command-guard-paths* '("sending" "sample_busy")))
(local (defconst *s03-transmitting-command-strobe-paths*
  '("done" "timed_out" "clear" "append_ok" "start" "seed_write" "respond")))
(local (defconst *s03-transmitting-command-guards*
  (s03-work-low-equations *s03-transmitting-command-guard-paths*)))
(local (defconst *s03-transmitting-command-checks*
  (s03-work-low-equations *s03-transmitting-command-strobe-paths*)))

(local (defund s03-transmitting-while-sampler-idle-expression (sending busy)
  (svex-call 'bitand
    (list 1 (svex-call 'bitand
              (list (svex-call '=== (list sending 1))
                    (svex-call '=== (list busy 0))))))))

(local (defconst *s03-transmitting-command-guard*
  (s03-transmitting-while-sampler-idle-expression
    (car *s03-transmitting-command-guards*) (cadr *s03-transmitting-command-guards*))))
(local (defconst *s03-transmitting-command-conflict*
  (s03-command-with-nonzero-observation *s03-transmitting-command-guard* *s03-transmitting-command-checks*)))

(local (make-event
  (s260-lrat-equality-event '*s03-transmitting-command-proof* *s03-transmitting-command-conflict* 0)))

(local (defthmd s03-defined-sending-and-idle-sampler-enable-the-transmitting-guard
  (implies (and (equal (svex-eval sending env) 1) (equal (svex-eval busy env) 0))
    (equal (svex-eval (s03-transmitting-while-sampler-idle-expression sending busy) env) 1))
  :hints (("Goal"
           :in-theory (e/d (s03-transmitting-while-sampler-idle-expression svex-eval-of-svex-call svex-apply
                            svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                            4vec-=== bool->vec 2vec 4vec-bitand 3vec-bitand)
                           (svex-eval))
           :do-not-induct t))))

(local (defthmd s03-transmitting-command-strobes-have-a-checked-constraint-on-the-compiled-source
  (and (s03-known-measured-paths-p *s03-transmitting-command-guard-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-transmitting-command-strobe-paths* *s03-work-probe-equations*)
       (equal (len *s03-transmitting-command-checks*) 7)
       (s260-checked-equality-p *s03-transmitting-command-conflict* 0 *s03-transmitting-command-proof*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-physical-transmitter-and-idle-sampler-disable-completion-and-all-command-strobes
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (and (equal (s260-pin "sending" pre) 1) (equal (s260-pin "sample_busy" pre) 0))
      (and (equal (s260-pin "done" pre) 0) (equal (s260-pin "timed_out" pre) 0) (equal (s260-pin "clear" pre) 0)
           (equal (s260-pin "append_ok" pre) 0) (equal (s260-pin "start" pre) 0)
           (equal (s260-pin "seed_write" pre) 0) (equal (s260-pin "respond" pre) 0))))
  :hints (("Goal"
           :use (s03-transmitting-command-strobes-have-a-checked-constraint-on-the-compiled-source
                 (:instance s03-defined-sending-and-idle-sampler-enable-the-transmitting-guard
                            (sending (car *s03-transmitting-command-guards*))
                            (busy (cadr *s03-transmitting-command-guards*)))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-transmitting-command-guard-paths*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths *s03-transmitting-command-strobe-paths*))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-transmitting-command-guard*) (checks *s03-transmitting-command-checks*)
                            (proof *s03-transmitting-command-proof*)))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-work-low-equations) (:e s03-command-with-nonzero-observation)
                                        (:e s03-transmitting-while-sampler-idle-expression)
                                        (:e len) (:e repeat) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
