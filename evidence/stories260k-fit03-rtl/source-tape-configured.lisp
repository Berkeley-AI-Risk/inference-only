(in-package "SV")
(include-book "source-tape-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-tape-configured-env-widths-fixed (env)
  (svex-envs-agree (acl2::alist-keys *s03-tape-mode-configuration*) *s03-tape-mode-configuration* env))

(local (defthmd s03-digital-pin-words-produce-a-valid-edge-environment
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
           (svex-env-p (s03-source-edge-environment prior pins common)))
  :hints (("Goal" :in-theory (enable s03-source-edge-environment s03-source-config svex-env-p acons)))))

(local (defthmd s03-fixed-fit03-configuration-has-the-checked-tape-mode
  (s03-tape-configured-env-widths-fixed (s03-source-config (s260-source-configuration)))
  :hints (("Goal" :in-theory (union-theories '((:e s03-tape-configured-env-widths-fixed)
                                              (:e s03-source-config) (:e s260-source-configuration))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-typed-fitting-keeps-the-configured-tape-modes
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
           (s03-tape-configured-env-widths-fixed
            (s03-source-edge-environment prior pins (s260-source-configuration))))
  :hints (("Goal"
           :use (s03-fixed-fit03-configuration-has-the-checked-tape-mode)
           :in-theory (enable s03-tape-configured-env-widths-fixed s03-source-edge-environment
                              svex-envs-agree svex-env-boundp svex-env-lookup)))))

(local (defthmd s03-tape-specializing-correct-widths-preserves-evaluation
  (implies (and (svex-env-p env) (s03-tape-configured-env-widths-fixed env))
    (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose equations *s03-tape-mode-configuration*)) env)
           (svexlist-eval equations env)))
  :hints (("Goal"
           :use ((:instance svex-envs-similar-of-append-when-agree-on-keys-superset
                            (vars (acl2::alist-keys *s03-tape-mode-configuration*))
                            (x *s03-tape-mode-configuration*) (y env)))
           :in-theory (enable s03-tape-configured-env-widths-fixed svex-env-append
                              svex-alist-eval svex-alist-eval-aux svexlist-eval-of-svexlist-compose
                              svexlist-rewrite-top-correct)))))

(defthm stories260k-fit03-configured-tape-edge-denotes-the-sdpx9b-memory-and-read-port
  (implies (and (bitp (car pins)) (bitp (cadr pins)))
    (let ((env (s03-source-edge-environment prior pins (s260-source-configuration))))
      (equal (s03-measured-paths *s03-tape-next-ports* (mv-nth 2 (s03-trained-work-edge prior pins)))
             (svexlist-eval *s03-tape-composed-equations* env))))
  :hints (("Goal"
           :use ((:instance s03-tape-specializing-correct-widths-preserves-evaluation
                            (equations (s03-work-high-equations *s03-tape-next-ports*))
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-tape-probes-follow-the-shared-sdpx9b-equations
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-tape-next-ports*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 s03-typed-fitting-keeps-the-configured-tape-modes
                 (:instance s03-digital-pin-words-produce-a-valid-edge-environment
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge (:e s03-work-high-equations)
                                       (:e s03-known-measured-paths-p) (:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
