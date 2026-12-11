(in-package "SV")
(include-book "source-sampled-observed-clear"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-active-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-service-reset-work-contact-is-the-bound-reset-bit
  (and (s03-known-measured-paths-p '("rst_n") *s03-work-probe-equations*)
       (s03-four-state-list-equal-p (s03-work-low-equations '("rst_n"))
                                  (list (svex-call 'concat (list 1 "rst_n" 0)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s03-work-low-equations) (:e svex-call))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-released-configured-source-environment-has-a-defined-reset-bit
  (implies (equal (car pins) 1)
    (equal (svexlist-eval (list (svex-call 'concat (list 1 "rst_n" 0)))
                         (s03-source-edge-environment prior pins common))
           '(1)))
  :hints (("Goal"
           :in-theory (e/d (s03-source-edge-environment svexlist-eval svex-eval svex-apply svex-env-fastlookup
                            svex-env-lookup-of-cons-split)
                           (svex-env-lookup svex-env-extract s03-source-config))))))

(local (defthmd s03-the-source-work-observer-reads-released-reset-directly-from-the-pin
  (implies (equal (car pins) 1)
    (equal (s260-pin "rst_n" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))) 1))
  :hints (("Goal"
           :use (s03-the-service-reset-work-contact-is-the-bound-reset-bit
                 s03-the-released-configured-source-environment-has-a-defined-reset-bit
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '("rst_n")) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-low-equations '("rst_n"))) (ys (list (svex-call 'concat (list 1 "rst_n" 0))))
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal (:e svar) (:e svex-call))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-source-and-work-projections-have-the-same-sampler-release-condition
  (implies (and (equal (s03-measured-paths '("rst_n" "clear") work-pre)
                       (s03-measured-paths '("rst_n" "clear") source-pre))
                (equal (s260-pin "rst_n" work-pre) 1) (equal (s260-pin "clear" work-pre) 0))
    (s03-release-sampling-without-clear-p source-pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin s03-release-sampling-without-clear-p cons-equal)
                           (svex-env-lookup))))))

(defthm stories260k-fit03-reference-sampling-without-clear-keeps-the-physical-core-parked-and-the-sampler-input-writes-disabled
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (configured (mv-nth 1 (s03-configured-source-edge prior pins common)))
       (receiver (s03-receiver-state prior))
       (partial (acl2::tp-get :partial sampled))
       (wait (acl2::tp-get :wait sampled))
       (inputs (s03-measured-paths *s03-sampler-service-paths* pre)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (equal (s14-rx-decode receiver) (acl2::tp-get :rx sampled))
                  (s03-physical-packet-header-state-p configured partial wait length core-busy sampler-busy done winner)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (equal (car (s03-head-saved-cursor prior)) 0)
                  (s03-sampled-numeric-timing-cut-ready-p (s03-service-sampler-state prior)))
      (and (equal (car (s03-head-saved-cursor next)) 0)
           (s03-source-isolated-sampler-controls-p inputs))))
  :hints (("Goal"
           :use (stories260k-fit03-the-observed-clear-pin-agrees-with-the-command-from-the-reference-receiver
                 s03-the-source-work-observer-reads-released-reset-directly-from-the-pin
                 (:instance s03-source-and-work-projections-have-the-same-sampler-release-condition
                            (work-pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (source-pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 stories260k-fit03-a-released-active-sampling-edge-keeps-the-core-parked-and-disables-sampler-input-writes
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "clear")) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-service-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-projection-preserves-the-source-state (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
