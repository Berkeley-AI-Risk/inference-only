(in-package "SV")
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-score-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-quiet-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-parked-busy-constraints*
  (pairlis$ (s03-delay-keys '("busy" "live" "start")) '(0 0 0)))

(defconst *s03-parked-clock-fixed-inputs*
  (append *s03-head-cursor-fixed-clocks* *s03-parked-busy-constraints*))

(defconst *s03-parked-next-busy-equation*
  (list (car (cadr *s03-head-schedule-equations*))))

(local (defthm s03-with-a-parked-core-the-specialized-busy-driver-is-zero
  (equal (svexlist-rewrite-top
          (svexlist-compose *s03-parked-next-busy-equation* *s03-parked-clock-fixed-inputs*))
         '(0))
  :rule-classes nil))

(local (defthmd s03-evaluated-parked-fixed-bindings-denote-their-constants
  (equal (svex-alist-eval *s03-parked-clock-fixed-inputs* env) *s03-parked-clock-fixed-inputs*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-evaluating-the-parked-busy-specialization-uses-its-fixed-inputs
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose equation bindings)) env)
         (svexlist-eval equation (append (svex-alist-eval bindings env) env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-one-zero-expression-gives-one-zero-word
  (equal (svexlist-eval '(0) env) '(0))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-kind svex-quote->val)))))

(local (defthmd s03-evaluating-the-parked-busy-driver-gives-zero
  (equal (svexlist-eval *s03-parked-next-busy-equation* (append *s03-parked-clock-fixed-inputs* env)) '(0))
  :hints (("Goal"
           :use (s03-with-a-parked-core-the-specialized-busy-driver-is-zero
                 s03-evaluated-parked-fixed-bindings-denote-their-constants
                 s03-evaluating-one-zero-expression-gives-one-zero-word
                 (:instance s03-evaluating-the-parked-busy-specialization-uses-its-fixed-inputs
                            (equation *s03-parked-next-busy-equation*) (bindings *s03-parked-clock-fixed-inputs*)))
           :in-theory (union-theories '((:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(defund s03-head-cursor-local-environment (pre)
  (append *s03-head-cursor-fixed-clocks*
          (pairlis$ *s03-head-cursor-dependencies* (s03-measured-paths *s03-head-cursor-pre-paths* pre))))

(local (defthmd s03-parked-physical-core-matches-the-busy-specialization
  (implies (and (equal (s03-head-contact "busy" pre) 0)
                (equal (s03-head-contact "live" pre) 0)
                (equal (s03-head-contact "start" pre) 0))
    (svex-envs-agree vars (append *s03-parked-clock-fixed-inputs* (s03-head-cursor-local-environment pre))
                         (s03-head-cursor-local-environment pre)))
  :hints (("Goal"
           :in-theory (enable s03-head-cursor-local-environment s03-measured-paths s03-head-contact
                              svex-envs-agree-by-witness svex-env-fix svex-env-lookup)))))

(local (defthmd s03-parked-physical-clock-has-zero-next-busy
  (implies (and (equal (s03-head-contact "busy" pre) 0)
                (equal (s03-head-contact "live" pre) 0)
                (equal (s03-head-contact "start" pre) 0))
    (equal (car (s03-clock-the-observed-head-cursor pre)) 0))
  :hints (("Goal"
           :use ((:instance s03-evaluating-the-parked-busy-driver-gives-zero
                            (env (s03-head-cursor-local-environment pre)))
                 (:instance s03-parked-physical-core-matches-the-busy-specialization
                            (vars (svexlist-vars *s03-parked-next-busy-equation*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-parked-next-busy-equation*)
                            (env1 (append *s03-parked-clock-fixed-inputs* (s03-head-cursor-local-environment pre)))
                            (env2 (s03-head-cursor-local-environment pre))))
           :in-theory (union-theories '(s03-clock-the-observed-head-cursor s03-head-cursor-local-environment
                                       svexlist-eval-of-cons svexlist-eval-nil car-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-measured-parked-core-stays-parked-without-a-start
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (s03-head-contact "busy" pre) 0)
                  (equal (s03-head-contact "live" pre) 0)
                  (equal (s03-head-contact "start" pre) 0))
      (equal (car (s03-head-saved-cursor next)) 0)))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 (:instance stories260k-fit03-physical-core-cursor-clocks-from-the-observed-head-contacts
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-parked-physical-clock-has-zero-next-busy
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defconst *s03-core-park-live-inputs* '("rst_n" "busy" "cancel" "fault"))
(defconst *s03-core-park-live-paths* (s260-child-paths '("core") *s03-core-park-live-inputs*))
(defconst *s03-core-park-live-form*
  '((bitand (bitand (bitand "rst_n" "busy") (bitnot "cancel")) (bitnot "fault"))))

(local (defthmd s03-physical-parked-core-live-and-store-cuts-match-the-compiled-logic
  (and (s03-pre-probe-cut-p *s03-core-park-live-inputs* *s03-core-park-live-paths*
                             '(("core" . "live")) *s03-core-park-live-form*)
       (s03-pre-probe-cut-p '("live" "final_age") '(("core" . "live") ("core" . "final_age"))
                             '(("core" . "store")) '((bitand "live" "final_age")))
       (s03-pre-probe-cut-p *s03-score-contact-input-keys* *s03-core-score-contacts*
                             '("score_write" "score_index" "score") *s03-score-port-expressions*)
       (s03-pre-probe-cut-p '("start") '("start") '(("core" . "start")) '("start")))
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-zero-masks-either-side-of-a-four-state-and
  (and (equal (4vec-bitand word 0) 0) (equal (4vec-bitand 0 word) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand 4vec 2vec 2vec->val)))))

(local (defthmd s03-reading-a-single-port-binding-leaves-its-value-opaque
  (equal (svex-env-lookup key (cons (cons name value) rest))
         (if (and (svar-p name) (equal (svar-fix key) name))
             (4vec-fix value)
           (svex-env-lookup key rest)))
  :hints (("Goal" :in-theory (enable svex-env-lookup svex-env-fix)))))

(local (defthmd s03-parked-core-live-cannot-operate-a-store
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "busy" pre) 0)
      (and (equal (s03-head-contact "live" pre) 0)
           (equal (s03-head-contact "store" pre) 0))))
  :hints (("Goal"
           :use (s03-physical-parked-core-live-and-store-cuts-match-the-compiled-logic
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-park-live-inputs*) (inputs *s03-core-park-live-paths*)
                            (outputs '(("core" . "live"))) (expressions *s03-core-park-live-form*))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("live" "final_age")) (inputs '(("core" . "live") ("core" . "final_age")))
                            (outputs '(("core" . "store"))) (expressions '((bitand "live" "final_age")))))
           :in-theory (e/d (s03-head-contact s03-measured-paths svexlist-eval svex-eval svex-kind
                            svex-var->name svex-apply s03-reading-a-single-port-binding-leaves-its-value-opaque
                            s03-zero-masks-either-side-of-a-four-state-and)
                           (svex-env-lookup svex-env-fix s03-work-edge
                            4vec-bitand 4vec-bitnot 4vec-fix 3vec-fix 4vec->upper 4vec->lower))))))

(local (defthmd s03-core-score-write-is-zero-when-store-is-low
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (equal (s03-head-contact "store" pre) 0)
      (equal (s03-measured-paths '("score_write") pre) '(0))))
  :hints (("Goal"
           :use (s03-physical-parked-core-live-and-store-cuts-match-the-compiled-logic
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-score-contact-input-keys*) (inputs *s03-core-score-contacts*)
                            (outputs '("score_write" "score_index" "score")) (expressions *s03-score-port-expressions*)))
           :in-theory (e/d (s03-head-contact s03-measured-paths svexlist-eval svex-eval svex-kind
                            svex-var->name svex-apply s03-reading-a-single-port-binding-leaves-its-value-opaque
                            s03-zero-masks-either-side-of-a-four-state-and)
                           (svex-env-lookup svex-env-fix s03-work-edge 4vec-bitand 4vec-==
                            4vec-concat 4vec-fix 3vec-fix 4vec->upper 4vec->lower))))))

(local (defthmd s03-sampling-active-core-start-cut-reads-the-packet-start
  (equal (svexlist-eval '("start") (pairlis$ '("start") (s03-measured-paths '("start") pre)))
         (s03-measured-paths '("start") pre))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths svexlist-eval svex-eval svex-kind svex-var->name
                            s03-reading-a-single-port-binding-leaves-its-value-opaque)
                           (4vec-fix))))))

(defthm stories260k-fit03-active-sampler-and-idle-core-disable-restart-and-both-sampler-writes
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (equal (s03-head-contact "busy" pre) 0)
                  (equal (svex-env-lookup "sample_busy" pre) 1))
      (and (equal (car (s03-head-saved-cursor next)) 0)
           (equal (s03-measured-paths '("score_write" "seed_write") pre) '(0 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-measured-parked-core-stays-parked-without-a-start
                 s03-physical-parked-core-live-and-store-cuts-match-the-compiled-logic
                 (:instance stories260k-fit03-measured-busy-sampler-disables-append-restart-and-seed-writes
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals '("start")) (inputs '("start")) (outputs '(("core" . "start"))) (expressions '("start")))
                 (:instance s03-sampling-active-core-start-cut-reads-the-packet-start
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-sampling-active-core-start-cut-reads-the-packet-start
                            (pre (mv-nth 1 (s03-source-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common))
                            (paths '("append_ok" "start" "seed_write")))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths '("sample_busy")))
                 (:instance s03-parked-core-live-cannot-operate-a-store
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-core-score-write-is-zero-when-store-is-low
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact
                                       s03-sampling-active-core-start-cut-reads-the-packet-start
                                       (:e s03-known-measured-paths-p) (:e svar) (:e svexlist-eval) (:e pairlis$)
                                       car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
