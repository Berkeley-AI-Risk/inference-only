(in-package "SV")
(include-book "source-transmit-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-work-tx-wire-paths* '("tx_ready" "uart_tx")))
(local (defconst *s03-work-post-transmit-binding*
  (pairlis$ *s03-transmit-unit-registers* (s03-work-high-equations *s03-tx-local-outputs*))))
(local (defconst *s03-work-post-transmit-outputs*
  (with-fast-alist *s03-work-post-transmit-binding*
    (svexlist-rewrite-top (svexlist-subst *s14-tx-outputs* *s03-work-post-transmit-binding*)))))

(local (defthmd s03-the-work-observers-post-tx-equations-are-the-uart-output-decode
  (and (s03-known-measured-paths-p *s03-work-tx-wire-paths* *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-tx-local-outputs* *s03-work-probe-equations*)
       (s03-four-state-list-equal-p (s03-work-high-equations *s03-work-tx-wire-paths*)
                                    *s03-work-post-transmit-outputs*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e s03-work-high-equations)
                                        (:e s03-four-state-list-equal-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-a-transmit-output-substitution-reads-the-decoded-input-list
  (implies (and (svarlist-p names) (equal (len names) (len terms)))
    (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst outputs (pairlis$ names terms))) env)
           (svexlist-eval outputs (pairlis$ names (svexlist-eval terms env)))))
  :hints (("Goal"
           :use ((:instance svex-alist-eval-of-pairlis$ (keys names) (vals terms)))
           :in-theory (union-theories '(svexlist-eval-of-svexlist-subst svexlist-rewrite-top-correct)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-four-saved-transmit-register-names-match-the-post-equation-arity
  (and (svarlist-p *s03-transmit-unit-registers*)
       (equal (len *s03-transmit-unit-registers*) (len (s03-work-high-equations *s03-tx-local-outputs*))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svarlist-p) (:e len) (:e s03-work-high-equations) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-post-tx-output-equations-decode-the-measured-uart-unit-registers
  (let ((post (mv-nth 2 (s03-work-edge env))))
    (equal (s03-measured-paths *s03-work-tx-wire-paths* post)
           (s14-tx-outputs (s03-measured-paths *s03-tx-local-outputs* post))))
  :hints (("Goal"
           :use (s03-the-work-observers-post-tx-equations-are-the-uart-output-decode
                 s03-the-four-saved-transmit-register-names-match-the-post-equation-arity
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-high-equations *s03-work-tx-wire-paths*))
                            (ys *s03-work-post-transmit-outputs*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-work-tx-wire-paths*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-tx-local-outputs*))
                 (:instance s03-evaluating-a-transmit-output-substitution-reads-the-decoded-input-list
                            (outputs *s14-tx-outputs*) (names *s03-transmit-unit-registers*)
                            (terms (s03-work-high-equations *s03-tx-local-outputs*))))
           :in-theory (union-theories '(s14-tx-outputs return-last (:e strip-cars) (:e s03-work-high-equations)
                                        (:e pairlis$) (:e svexlist-rewrite-top) (:e svexlist-subst))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-measured-post-tx-vector-contains-the-actual-wire
  (equal (cadr (s03-measured-paths *s03-work-tx-wire-paths* post)) (s260-pin "uart_tx" post))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin) (svex-env-lookup))))))

(defthmd s03-the-physical-post-edge-uart-tx-pin-reads-the-next-saved-transmitter
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (equal (s260-pin "uart_tx" post) (s14-wire-level (s03-saved-transmitter next))))
  :hints (("Goal"
           :use (s03-released-source-transmitter-projections-carry-across-the-edge
                 (:instance s03-the-post-tx-output-equations-decode-the-measured-uart-unit-registers
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-measured-post-tx-vector-contains-the-actual-wire
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-transmitter-readback s14-wire-level car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
