(in-package "SV")
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-simple-alu"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-first-issue-port-at-pc-zero-is-the-copy-of-the-saved-tape-read
  (equal (car (svexlist-eval (s260-instruction-arguments 0) (s03-pre-head-operand-bindings pre)))
         (4vec-concat 64 (4vec-sign-ext 10 (s03-head-contact "tape_data" pre)) 0))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources) s03-measured-paths
                              s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(local (defthmd s03-the-opening-issue-uses-the-actual-tape-output-register
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (equal (s03-head-contact "tape_data" pre) (s03-saved-tape-fetch prior)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (pins pin) (paths *s03-saved-tape-fetch-paths*)))
           :in-theory (union-theories '(s03-saved-tape-fetch s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-opening-issue-observer-decodes-a-nine-bit-tape-word-without-changing-it
  (implies (unsigned-byte-p 9 token)
    (equal (s260-pin-word (4vec-concat 64 (4vec-sign-ext 10 token) 0) 64 t) token))
  :rule-classes nil))

(local (defthmd s03-the-opening-issue-cursor-projects-pc-zero
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 0 2 0 0 0 0 pos limit))
    (equal (s03-head-contact "pc" pre) 0))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal
                                        car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-actual-opening-issue-observer-reads-the-full-saved-tape-token
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (token (s03-saved-tape-fetch prior)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 0 2 0 0 0 0 pos limit))
                  (unsigned-byte-p 9 token))
      (equal (s260-pin-word (car (s260-port-values (s260-operand-outputs) observed-pre)) 64 t) token)))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-opening-issue-cursor-projects-pc-zero
                            (pre (mv-nth 1 (s03-work-edge
                                             (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-opening-issue-uses-the-actual-tape-output-register
                            (common (s260-source-configuration)))
                 (:instance s03-the-first-issue-port-at-pc-zero-is-the-copy-of-the-saved-tape-read
                            (pre (mv-nth 1 (s03-work-edge
                                             (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-opening-issue-observer-decodes-a-nine-bit-tape-word-without-changing-it
                            (token (s03-saved-tape-fetch prior)))
                 (:instance stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
