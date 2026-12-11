(in-package "SV")
(include-book "source-final-normalization-x-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-saved-final-normalization-x-operand (saved)
  (car (svexlist-eval (s03-work-low-equations '(("core" . "x_q"))) saved)))

(local (defthmd s03-the-physical-activation-read-port-is-a-saved-contact-across-the-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "x_q" pre) (s03-saved-final-normalization-x-operand prior))
         (equal (s03-head-contact "x_q" post) (s03-saved-final-normalization-x-operand next))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "x_q")))))
           :in-theory (union-theories '(s03-saved-final-normalization-x-operand s03-head-contact s03-measured-paths
                                        (:e s03-contact-saved-state-check-p) (:e svar)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-cropping-an-already-defined-sixteen-bit-activation-leaves-its-word
  (implies (unsigned-byte-p 16 word)
    (equal (4vec-zero-ext 16 word) word))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(defthm stories260k-fit03-the-final-square-and-gain-fetch-clocks-deliver-the-selected-saved-activation-to-issue
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (word (s03-physical-pre-normalization-x-word lane prior)))
    (implies (and (member-equal pc '(91 94)) (unsigned-byte-p 6 lane)
                  (unsigned-byte-p 16 word)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* fetch) (list pc 0 lane 0 1 0))
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* waiting) (list pc 1 lane 0 1 0)))
      (equal (s03-head-contact "x_q" issue) word)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-final-normalization-preserves-the-activation-bank-and-fetches-the-selected-lane
                            (pins fetch-pin) (probe lane) (age 0) (column 0) (store 0))
                 (:instance stories260k-fit03-final-normalization-preserves-the-activation-bank-and-fetches-the-selected-lane
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin) (probe lane) (age 1) (column 0) (store 0))
                 (:instance s03-the-physical-activation-read-port-is-a-saved-contact-across-the-clock (pins fetch-pin))
                 (:instance s03-the-physical-activation-read-port-is-a-saved-contact-across-the-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pins wait-pin))
                 (:instance s03-the-physical-activation-read-port-is-a-saved-contact-across-the-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common))))
                            (pins issue-pin))
                 (:instance s03-cropping-an-already-defined-sixteen-bit-activation-leaves-its-word
                            (word (s03-physical-pre-normalization-x-word lane prior))))
           :in-theory (union-theories '(member-equal (:e equal) (:e <) (:e unsigned-byte-p) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-the-square-and-gain-issue-recipes-select-the-sign-extended-activation
  (let ((word (4vec-concat 64 (4vec-sign-ext 16 (s03-head-contact "x_q" pre)) 0))
        (args (svexlist-eval (s260-instruction-arguments pc) (s03-pre-head-operand-bindings pre))))
    (and (implies (equal pc 91) (and (equal (nth 1 args) word) (equal (nth 2 args) word)))
         (implies (equal pc 94) (equal (nth 0 args) word))))
  :hints (("Goal"
           :cases ((equal pc 91) (equal pc 94))
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(defthm stories260k-fit03-final-square-and-gain-issue-use-the-signed-fetched-activation-on-their-physical-ports
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (word (4vec-concat 64 (4vec-sign-ext 16 (s03-head-contact "x_q" pre)) 0)))
    (and (implies (equal (s03-head-contact "pc" pre) 91)
           (and (equal (s03-head-contact "arg1" pre) word) (equal (s03-head-contact "arg2" pre) word)))
         (implies (equal (s03-head-contact "pc" pre) 94) (equal (s03-head-contact "arg0" pre) word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-square-and-gain-issue-recipes-select-the-sign-extended-activation
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-operand-outputs)
                                        (:e svar) (:e natp) (:e <) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
