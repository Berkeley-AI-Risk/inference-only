(in-package "SV")
(include-book "source-parser-physical-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-service-tape-counters"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-parser-and-counter-paths*
  (append *s03-physical-parser-prefix-fields* *s03-tape-counter-state-paths*))

(defund s03-saved-parser-and-counters (prior)
  (svexlist-eval (s03-work-low-equations *s03-parser-and-counter-paths*) prior))

(local (defthmd s03-parser-and-counter-observations-are-declared-saved-contact-projections
  (s03-contact-saved-state-check-p *s03-parser-and-counter-paths*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                            (theory 'minimal-theory))))))

(defthm stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-source-edge env)))
    (and (equal (s03-measured-paths *s03-parser-and-counter-paths* pre) (s03-saved-parser-and-counters prior))
         (equal (s03-measured-paths *s03-parser-and-counter-paths* post) (s03-saved-parser-and-counters next))))
  :hints (("Goal"
           :use (s03-parser-and-counter-observations-are-declared-saved-contact-projections
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-parser-and-counter-paths*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-parser-and-counter-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-projection-preserves-the-source-state (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-saved-parser-and-counters (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defconst *s03-parser-reset-input-binding* '(("rst_n" . 0)))

(defund s03-specialized-parser-and-counter-reset-equations ()
  (with-fast-alist *s03-parser-reset-input-binding*
    (svexlist-rewrite-top
     (svexlist-compose (s03-work-high-equations *s03-parser-and-counter-paths*) *s03-parser-reset-input-binding*))))

(local (defthmd s03-the-compiled-parser-and-counter-reset-equations-specialize-to-zero
  (equal (s03-specialized-parser-and-counter-reset-equations) '(0 0 0 0 0 0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-specialized-parser-and-counter-reset-equations))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-eight-literal-reset-zeroes-evaluate-to-eight-zero-words
  (equal (svexlist-eval '(0 0 0 0 0 0 0 0) env) '(0 0 0 0 0 0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil
                                        svex-eval-of-quoted (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-reset-input-constant-evaluates-to-its-literal-binding
  (equal (svex-alist-eval *s03-parser-reset-input-binding* env) *s03-parser-reset-input-binding*)
  :hints (("Goal" :in-theory (enable svex-alist-eval svex-alist-eval-aux)))))

(local (defthmd s03-the-specialized-scalar-equations-use-the-fixed-reset-input
  (equal (svexlist-eval (s03-specialized-parser-and-counter-reset-equations) env)
         (svexlist-eval (s03-work-high-equations *s03-parser-and-counter-paths*) (acons "rst_n" 0 env)))
  :hints (("Goal"
           :use (s03-the-compiled-reset-input-constant-evaluates-to-its-literal-binding
                 (:instance svexlist-eval-of-svexlist-compose
                            (x (s03-work-high-equations *s03-parser-and-counter-paths*))
                            (a *s03-parser-reset-input-binding*)))
           :in-theory (union-theories '(s03-specialized-parser-and-counter-reset-equations return-last svexlist-rewrite-top-correct
                                        binary-append acons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reset-scalar-specialization-evaluates-to-the-zero-parser-tuple
  (equal (svexlist-eval (s03-work-high-equations *s03-parser-and-counter-paths*) (acons "rst_n" 0 env))
         '(0 0 0 0 0 0 0 0))
  :hints (("Goal"
           :use (s03-the-compiled-parser-and-counter-reset-equations-specialize-to-zero
                 s03-the-specialized-scalar-equations-use-the-fixed-reset-input)
           :in-theory (union-theories '(s03-eight-literal-reset-zeroes-evaluate-to-eight-zero-words)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-sampled-reset-initializes-the-saved-packet-prefix-and-tape-counters
  (equal (s03-saved-parser-and-counters (mv-nth 0 (s03-configured-source-edge prior (list 0 rx) common)))
         '(0 0 0 0 0 0 0 0))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                            (pins (list 0 rx)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-parser-and-counter-paths*) (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-parser-and-counter-paths*) (env (s03-source-edge-environment prior (list 0 rx) common)))
                 (:instance s03-the-reset-scalar-specialization-evaluates-to-the-zero-parser-tuple
                            (env (cdr (s03-source-edge-environment prior (list 0 rx) common)))))
           :in-theory (union-theories '(s03-configured-source-edge s03-source-edge-environment acons
                                        (:e s03-known-measured-paths-p) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
