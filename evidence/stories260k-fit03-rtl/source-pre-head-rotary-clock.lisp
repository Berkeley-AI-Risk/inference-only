(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-port" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-checked-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))

(defconst *s03-rotary-clock-input-paths*
  '(("core" "rotary_rom" . "CE") ("core" "rotary_rom" . "AD") ("core" . "cos_q")))
(defconst *s03-rotary-clock-output-paths* '(("core" . "cos_q")))

(defconst *s03-rotary-clock-model-bindings*
  (pairlis$ (s03-output-keys '(("core" "rotary_rom" . "awidth") ("core" "rotary_rom" . "ram_MEM")))
            (list 10 (s260-rom-bit-image :rotary))))

(defconst *s03-rotary-clock-input-equations*
  (s03-compose-sampler-fields (s03-output-keys *s03-rotary-clock-input-paths*)
    (append *s03-extra-core-effect-probe-equations* *s03-work-probe-equations*) *s03-low-clock*))

(defund s03-rotary-bypass-expression ()
  (let* ((address (svex-call 'concat (list 4 0 '(rsh 4 "address"))))
         (word (svex-call 'partsel (list address 16 (s260-rom-bit-image :rotary)))))
    (svex-call 'concat (list 16 (svex-call '?* (list "enable" word "old")) 0))))

(local (defconst *s03-rotary-clock-output-equations*
  (s260-specialize-expressions (s03-work-high-equations *s03-rotary-clock-output-paths*)
                               *s03-rotary-clock-model-bindings*)))

(local (defconst *s03-expected-rotary-clock-equations*
  (let ((binding (pairlis$ '("enable" "address" "old") *s03-rotary-clock-input-equations*)))
    (with-fast-alist binding
      (s260-specialize-expressions
        (svexlist-rewrite-top (svexlist-subst (list (s03-rotary-bypass-expression)) binding))
        *s03-rotary-clock-model-bindings*)))))

(local (make-event
  (s260-lrat-equality-event '*s03-rotary-bypass-clock-proof* (car *s03-rotary-clock-output-equations*)
                                                            (car *s03-expected-rotary-clock-equations*))))

(local (defthmd s03-the-rotary-bypass-clock-check-replays
  (s260-checked-equality-p (car *s03-rotary-clock-output-equations*)
                          (car *s03-expected-rotary-clock-equations*) *s03-rotary-bypass-clock-proof*)
  :hints (("Goal" :in-theory (union-theories '((:e s260-checked-equality-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-low-rotary-probe-of-the-bypass-word-comes-from-the-saved-state
  (s03-contact-saved-state-check-p *s03-rotary-clock-output-paths*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-compiled-rotary-clock-substitution-evaluates-at-the-bound-port-words
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-subst (list term) bindings)) env)
         (list (svex-eval term (svex-alist-eval bindings env))))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst
                                        svexlist-eval-of-cons svexlist-eval-nil)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-configured-rotary-bypass-output-is-carried-by-the-exact-source-clock
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env)))
    (and (equal (s03-measured-paths *s03-rotary-clock-output-paths* pre)
                (svexlist-eval (s03-work-low-equations *s03-rotary-clock-output-paths*) prior))
         (equal (s03-measured-paths *s03-rotary-clock-output-paths* post)
                (svexlist-eval (s03-work-low-equations *s03-rotary-clock-output-paths*) next))))
  :hints (("Goal"
           :use (s03-the-low-rotary-probe-of-the-bypass-word-comes-from-the-saved-state
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-rotary-clock-output-paths*)))
           :in-theory (theory 'minimal-theory))))

(defthmd s03-the-compiled-rotary-clock-matches-the-configured-rom-read-or-hold
  (let* ((inputs (svexlist-eval *s03-rotary-clock-input-equations* env))
         (outputs (s03-measured-paths *s03-rotary-clock-output-paths* (mv-nth 2 (s03-work-edge env)))))
    (implies (s260-binding-agrees-p *s03-rotary-clock-model-bindings* env)
      (equal outputs
             (list (svex-eval (s03-rotary-bypass-expression) (pairlis$ '("enable" "address" "old") inputs))))))
  :hints (("Goal"
           :use (s03-the-rotary-bypass-clock-check-replays
                 (:instance s260-lrat-svex-equality (a (car *s03-rotary-clock-output-equations*))
                            (b (car *s03-expected-rotary-clock-equations*)) (proof *s03-rotary-bypass-clock-proof*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths *s03-rotary-clock-output-paths*))
                 (:instance s260-specialized-expressions-denote (xs (s03-work-high-equations *s03-rotary-clock-output-paths*))
                            (bindings *s03-rotary-clock-model-bindings*))
                 (:instance s260-specialized-expressions-denote
                            (xs (svexlist-rewrite-top
                                 (svexlist-subst (list (s03-rotary-bypass-expression))
                                   (pairlis$ '("enable" "address" "old") *s03-rotary-clock-input-equations*))))
                            (bindings *s03-rotary-clock-model-bindings*))
                 (:instance s03-the-compiled-rotary-clock-substitution-evaluates-at-the-bound-port-words
                            (term (s03-rotary-bypass-expression))
                            (bindings (pairlis$ '("enable" "address" "old") *s03-rotary-clock-input-equations*)))
                 (:instance svex-alist-eval-of-pairlis$ (keys '("enable" "address" "old"))
                            (vals *s03-rotary-clock-input-equations*)))
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-subst
                                        svexlist-eval-of-cons svexlist-eval-nil return-last
                                        (:e s03-known-measured-paths-p) (:e len) (:e svarlist-p)
                                        (:e svexlist-rewrite-top) (:e svexlist-subst) (:e pairlis$)
                                        (:e s260-specialize-expressions)
                                        (:e s03-rotary-bypass-expression) (:e s03-work-high-equations))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
