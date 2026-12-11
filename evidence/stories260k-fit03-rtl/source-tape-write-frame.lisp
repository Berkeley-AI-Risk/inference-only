(in-package "SV")
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-configured-tape-equations-read-the-exact-pre-edge-ports
  (equal (svexlist-eval *s03-tape-input-equations* env)
         (s03-measured-paths *s03-tape-prior-ports* (mv-nth 1 (s03-work-edge env))))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-tape-prior-ports*))
                 (:instance s03-four-state-list-equal-denotes
                            (xs *s03-tape-input-equations*) (ys (s03-work-low-equations *s03-tape-prior-ports*))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthm s03-the-tape-write-output-composes-with-the-compiled-input-equations
  (equal *s03-tape-composed-equations*
         (svexlist-rewrite-top (svexlist-subst (s260-tape-output-equations) *s03-tape-local-bindings*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e svexlist-rewrite-top) (:e svexlist-subst) (:e s260-tape-output-equations))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-a-tape-output-substitution-evaluates-in-the-composed-environment
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst expressions bindings)) env)
         (svexlist-eval expressions (svex-alist-eval bindings env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-tape-composed-output-uses-the-measured-primitive-input-values
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (svexlist-eval *s03-tape-composed-equations* env)
           (svexlist-eval (s260-tape-output-equations) (s03-measured-tape-primitive-inputs pre))))
  :hints (("Goal"
           :use (s03-the-configured-tape-equations-read-the-exact-pre-edge-ports
                 s03-the-tape-write-output-composes-with-the-compiled-input-equations
                 (:instance s03-a-tape-output-substitution-evaluates-in-the-composed-environment
                            (expressions (s260-tape-output-equations)) (bindings *s03-tape-local-bindings*))
                 (:instance svex-alist-eval-of-pairlis$
                            (keys *s260-tape-frame-vars*) (vals *s03-tape-input-equations*)))
           :in-theory (union-theories '(s03-measured-tape-primitive-inputs (:e pairlis$) (:e svarlist-p) (:e len))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-configured-write-mux-retains-each-physical-tape-word-when-the-write-port-is-low
  (let* ((pre (mv-nth 1 (s03-trained-work-edge prior pins)))
         (post (mv-nth 2 (s03-trained-work-edge prior pins)))
         (inputs (s03-measured-tape-primitive-inputs pre))
         (ram (svex-env-lookup "ram" inputs)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (equal (svex-env-lookup "we" inputs) 0))
      (equal (s260-physical-tape-word probe (car (s03-measured-paths *s03-tape-next-ports* post)))
             (s260-physical-tape-word probe ram))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-tape-edge-denotes-the-sdpx9b-memory-and-read-port
                 (:instance s03-the-tape-composed-output-uses-the-measured-primitive-input-values
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s260-eval-tape-output-crop
                            (env (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins)))))
                 (:instance s260-four-state-physical-store
                            (env (s03-measured-tape-primitive-inputs (mv-nth 1 (s03-trained-work-edge prior pins))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge car-cons cdr-cons (:e equal) (:e bitp))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-tape-probes-read-the-pre-and-post-physical-saved-arrays
  (b* (((mv next pre post) (s03-trained-work-edge prior pins)))
    (and (equal (svex-env-lookup "ram" (s03-measured-tape-primitive-inputs pre)) (s03-saved-physical-tape-array prior))
         (equal (car (s03-measured-paths *s03-tape-next-ports* post)) (s03-saved-physical-tape-array next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-array-path*) (common (s260-source-configuration))))
           :in-theory (e/d (s03-trained-work-edge s03-measured-tape-primitive-inputs s03-measured-paths
                            s03-saved-physical-tape-array svex-env-lookup-of-cons-split pairlis$
                            (:e s03-contact-saved-state-check-p))
                           (svex-env-lookup svexlist-eval s03-work-edge s03-source-edge-environment s03-work-low-equations))))))

(defthm stories260k-fit03-a-configured-edge-with-the-write-port-low-frames-the-physical-tape-regardless-of-read-controls
  (b* ((pre (mv-nth 1 (s03-trained-work-edge prior pins)))
       (next (mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration)))))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 11 probe)
                  (equal (svex-env-lookup "we" (s03-measured-tape-primitive-inputs pre)) 0))
      (equal (s260-physical-tape-word probe (s03-saved-physical-tape-array next))
             (s260-physical-tape-word probe (s03-saved-physical-tape-array prior)))))
  :hints (("Goal"
           :use (s03-the-configured-write-mux-retains-each-physical-tape-word-when-the-write-port-is-low
                 s03-the-tape-probes-read-the-pre-and-post-physical-saved-arrays
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
