(in-package "SV")
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-tape-read-enable-and-address-are-the-observed-physical-ports
  (s03-pre-probe-cut-p *s03-core-tape-fetch-inputs* *s03-core-tape-fetch-input-paths*
                       *s03-core-tape-fetch-output-paths* *s03-core-tape-fetch-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-tape-read-port-enables-only-on-the-live-pc-zero-entry-clock
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (bitp live))
    (equal (car (svexlist-eval *s03-core-tape-fetch-equations*
                              (pairlis$ *s03-core-tape-fetch-inputs* (list live age pc position))))
           (if (and (equal live 1) (equal pc 0) (equal age 0)) 1 0)))
  :rule-classes nil))

(local (defconst *s03-saved-tape-bypass-inputs* '(("tape_ram" . "bp_reg_sync"))))
(local (defconst *s03-saved-tape-bypass-expressions* '((concat 9 "old" 0))))

(local (defthmd s03-the-physical-tape-data-input-is-the-nine-bit-bypass-register
  (s03-pre-probe-cut-p '("old") *s03-saved-tape-bypass-inputs* *s03-saved-tape-fetch-paths*
                       *s03-saved-tape-bypass-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-selected-tape-bypass-expression-evaluates-to-the-held-word
  (equal (svexlist-eval *s03-saved-tape-bypass-expressions* (list (cons "old" word)))
         (list (4vec-concat 9 word 0)))
  :hints (("Goal" :in-theory (enable svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(local (defthmd s03-the-tape-primitive-environment-contains-the-observed-read-enable-and-bypass-word
  (let ((env (s03-measured-tape-primitive-inputs pre)))
    (and (equal (svex-env-lookup "re" env)
                (car (s03-measured-paths *s03-core-tape-fetch-output-paths* pre)))
         (equal (s03-measured-paths *s03-saved-tape-bypass-inputs* pre) (list (svex-env-lookup "old" env)))
         (equal (cadr (s03-measured-paths *s03-tape-next-ports* pre))
                (car (s03-measured-paths *s03-saved-tape-fetch-paths* pre)))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-tape-primitive-inputs s03-measured-paths pairlis$
                            svex-env-lookup-of-cons-split 4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup))))))

(local (defthmd s03-a-nonentry-tape-clock-has-a-disabled-physical-read-contact
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (inputs (s03-measured-tape-primitive-inputs pre)))
    (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (bitp live)
                  (or (not (equal live 1)) (not (equal pc 0)) (not (equal age 0)))
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list live age pc position)))
      (equal (svex-env-lookup "re" inputs) 0)))
  :hints (("Goal"
           :use (s03-the-tape-read-enable-and-address-are-the-observed-physical-ports
                 s03-the-tape-read-port-enables-only-on-the-live-pc-zero-entry-clock
                 (:instance s03-the-tape-primitive-environment-contains-the-observed-read-enable-and-bypass-word
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-tape-fetch-inputs*) (inputs *s03-core-tape-fetch-input-paths*)
                            (outputs *s03-core-tape-fetch-output-paths*) (expressions *s03-core-tape-fetch-equations*)))
           :in-theory (set-difference-theories (theory 'minimal-theory) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-cropped-old-bypass-word-is-the-saved-tape-input-before-the-clock
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-work-edge env)))
         (inputs (s03-measured-tape-primitive-inputs pre)))
    (equal (4vec-concat 9 (svex-env-lookup "old" inputs) 0) (s03-saved-tape-fetch prior)))
  :hints (("Goal"
           :use (s03-the-physical-tape-data-input-is-the-nine-bit-bypass-register
                 (:instance s03-the-tape-primitive-environment-contains-the-observed-read-enable-and-bypass-word
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-selected-tape-bypass-expression-evaluates-to-the-held-word
                            (word (svex-env-lookup "old" (s03-measured-tape-primitive-inputs
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-fetch-paths*))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals '("old")) (inputs *s03-saved-tape-bypass-inputs*)
                            (outputs *s03-saved-tape-fetch-paths*) (expressions *s03-saved-tape-bypass-expressions*)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-saved-tape-fetch (:e s03-contact-saved-state-check-p)
                                          acl2::pairlis$-of-cons (:e pairlis$) car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-the-configured-tape-read-holds-its-saved-token-after-the-entry-fetch
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre &) (s03-trained-work-edge prior pins))
       (inputs (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" inputs)) (slot (svex-env-lookup "slot" inputs)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (bitp live)
                  (or (not (equal live 1)) (not (equal pc 0)) (not (equal age 0)))
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* (mv-nth 1 (s03-work-edge env)))
                         (list live age pc position)))
      (equal (s03-saved-tape-fetch next) (s03-saved-tape-fetch prior))))
  :hints (("Goal"
           :use ((:instance s03-a-nonentry-tape-clock-has-a-disabled-physical-read-contact
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-cropped-old-bypass-word-is-the-saved-tape-input-before-the-clock
                            (common (s260-source-configuration)))
                 (:instance s03-the-tape-primitive-environment-contains-the-observed-read-enable-and-bypass-word
                            (pre (mv-nth 2 (s03-trained-work-edge prior pins))))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-fetch-paths*) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-configured-source-tape-reads-and-updates-exactly-the-addressed-words (probe 0)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-saved-tape-fetch (:e s03-contact-saved-state-check-p)
                                          (:e bitp) (:e unsigned-byte-p) (:e equal)
                                          car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
