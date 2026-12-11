(in-package "SV")
(include-book "source-sampled-step-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-service-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-step-owner-start-expr* (car (s03-work-low-equations '("start")))))
(local (defconst *s03-step-owner-next-busy-expr* (car (s03-work-high-equations '("core_busy")))))

(local (defconst *s03-step-owner-next-busy-not-one*
  (svex-call 'bitnot (list (svex-call '=== (list *s03-step-owner-next-busy-expr* 1))))))

(local (defconst *s03-step-owner-conflict*
  (s03-command-with-nonzero-observation *s03-step-owner-start-expr* (list *s03-step-owner-next-busy-not-one*))))

(local (make-event
  (s260-lrat-equality-event '*s03-step-owner-certificate* *s03-step-owner-conflict* 0)))

(local (defthmd s03-the-start-to-busy-miter-is-checked-on-the-real-probes
  (and (s03-known-measured-paths-p '("start") *s03-work-probe-equations*)
       (s03-known-measured-paths-p '("core_busy") *s03-work-probe-equations*)
       (s260-checked-equality-p *s03-step-owner-conflict* 0 *s03-step-owner-certificate*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-zero-next-busy-error-means-the-actual-post-busy-is-one
  (implies (equal (svexlist-eval (list (svex-call 'bitnot (list (svex-call '=== (list expr 1))))) env) '(0))
    (equal (svex-eval expr env) 1))
  :hints (("Goal"
           :in-theory (e/d (svex-eval-of-svex-call svex-apply svexlist-eval
                            4vec-bitnot 4vec-=== bool->vec 2vec svex-eval-of-quoted)
                           (svex-eval))
           :do-not-induct t))))

(defthmd s03-the-accepted-physical-start-clock-asserts-the-post-edge-core-busy-contact
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (equal (s260-pin "start" pre) 1)
      (equal (s260-pin "core_busy" post) 1)))
  :hints (("Goal"
           :use (s03-the-start-to-busy-miter-is-checked-on-the-real-probes
                 (:instance s03-a-zero-next-busy-error-means-the-actual-post-busy-is-one
                            (expr *s03-step-owner-next-busy-expr*))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("start")))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths '("core_busy")))
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-step-owner-start-expr*) (checks (list *s03-step-owner-next-busy-not-one*))
                            (proof *s03-step-owner-certificate*)))
           :in-theory (union-theories '(s03-measured-paths s260-pin
                                        svexlist-eval-of-cons svexlist-eval-nil cons-equal
                                        (:e s03-work-low-equations) (:e s03-work-high-equations)
                                        (:e s03-command-with-nonzero-observation)
                                        (:e svex-call) (:e repeat) (:e len) (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-accepted-launch-has-quiet-ownership-controls-before-the-edge
  (implies (equal (s03-measured-paths *s03-step-launch-quiet-paths* pre)
                  (repeat (len *s03-step-launch-quiet-paths*) 0))
    (and (equal (s260-pin "clear" pre) 0) (equal (s260-pin "done" pre) 0) (equal (s260-pin "core_busy" pre) 0)))
  :hints (("Goal"
           :use ((:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-step-launch-quiet-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "clear"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "done"))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (paths *s03-step-launch-quiet-paths*) (sample pre) (path "core_busy")))
           :in-theory (union-theories '((:e member-equal)) (theory 'minimal-theory))))))

(defthmd s03-the-observer-starts-owning-the-new-step-on-the-physical-launch-clock
  (b* (((mv & pre &) (s03-trained-work-edge prior pins)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "start" pre) 1))
      (equal (mv-nth 2 (s03-observe-sampled-source-edge prior pins edge ghost)) (list edge nil))))
  :hints (("Goal"
           :use ((:instance s03-the-accepted-physical-start-clock-asserts-the-post-edge-core-busy-contact
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-an-accepted-step-launch-has-no-pre-edge-core-sampler-or-tape-work
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-accepted-launch-has-quiet-ownership-controls-before-the-edge
                            (pre (mv-nth 1 (s03-trained-work-edge prior pins)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-observe-sampled-source-edge
                                        s03-sampled-observer-next-ownership
                                        mv-nth car-cons cdr-cons (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
