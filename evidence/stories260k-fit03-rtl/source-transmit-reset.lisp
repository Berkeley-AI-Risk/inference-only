(in-package "SV")
(include-book "source-transmit-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defconst *s03-transmitter-reset-outputs*
  (append *s03-transmit-reply-registers* *s03-tx-local-outputs*)))

(local (defthmd s03-the-compiled-transmit-reset-registers-have-the-defined-idle-values
  (and (s03-known-measured-paths-p *s03-transmitter-reset-outputs* *s03-work-probe-equations*)
       (s03-four-state-list-equal-p
        (s260-specialize-expressions (s03-work-high-equations *s03-transmitter-reset-outputs*) '(("rst_n" . 0)))
        '(0 0 0 0 0 0 0 0 1023 0)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-four-state-list-equal-p)
                                        (:e s03-work-high-equations) (:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reset-pin-provides-the-transmitter-reset-binding
  (implies (equal (car pins) 0)
    (s260-binding-agrees-p '(("rst_n" . 0)) (s03-source-edge-environment prior pins common)))
  :hints (("Goal"
           :in-theory (enable s260-binding-agrees-p s03-source-edge-environment
                              acons svex-env-lookup-of-cons-split)))))

(local (defthmd s03-the-ten-post-reset-values-are-the-serializer-and-physical-transmitter
  (implies (equal (s03-measured-paths *s03-transmitter-reset-outputs* post)
                  '(0 0 0 0 0 0 0 0 1023 0))
    (equal (s03-transmitter-readback post) '((0 0 0 0 0 0) (0 0 1023 0))))
  :hints (("Goal"
           :in-theory (e/d (s03-transmitter-readback s03-measured-paths cons-equal)
                           (svex-env-lookup))
           :do-not-induct t))))

(defthm stories260k-fit03-the-sampled-reset-establishes-the-entire-saved-transmitter-idle-state
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next & &) (s03-work-edge env)))
    (implies (equal (car pins) 0)
      (equal (s03-saved-transmitter next) '((0 0 0 0 0 0) (0 0 1023 0)))))
  :hints (("Goal"
           :use (s03-released-source-transmitter-projections-carry-across-the-edge
                 s03-the-compiled-transmit-reset-registers-have-the-defined-idle-values
                 s03-the-reset-pin-provides-the-transmitter-reset-binding
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-transmitter-reset-outputs*)
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s260-specialized-expressions-denote
                            (xs (s03-work-high-equations *s03-transmitter-reset-outputs*)) (bindings '(("rst_n" . 0)))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s260-specialize-expressions
                                  (s03-work-high-equations *s03-transmitter-reset-outputs*) '(("rst_n" . 0))))
                            (ys '(0 0 0 0 0 0 0 0 1023 0)) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-ten-post-reset-values-are-the-serializer-and-physical-transmitter
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
