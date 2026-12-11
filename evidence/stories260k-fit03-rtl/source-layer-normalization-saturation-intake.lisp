(in-package "SV")
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-both-layer-saturation-instructions-decode-to-the-simple-saturation-operation
  (implies (and (member-equal pc '(9 66)) (unsigned-byte-p 7 pos))
    (equal (car (s14-progress-decode pc pos)) 10))
  :rule-classes nil))

(local (defthmd s03-layer-saturation-fetch-inputs-project-from-the-measured-live-memory-clock
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane 0 1 0))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-one-released-layer-saturation-intake-clock-exposes-the-fetch-inputs-and-next-age
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (after (list 1 0 pc (1+ age) lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(9 66)) (member-equal age '(0 1)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after)
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 s03-both-layer-saturation-instructions-decode-to-the-simple-saturation-operation
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (i lane) (j 0) (k 0))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (i lane) (j 0) (k 0))
                 (:instance s03-layer-saturation-fetch-inputs-project-from-the-measured-live-memory-clock
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (union-theories '(member-equal nth len true-listp
                                        car-cons cdr-cons (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-layer-saturation-selects-the-physical-a-latch-as-its-first-operand
  (implies (member-equal pc '(9 66))
    (equal (car (svexlist-eval (s260-instruction-arguments pc) (s03-pre-head-operand-bindings pre)))
           (4vec-concat 64 (s03-head-contact "a_operand" pre) 0)))
  :hints (("Goal"
           :in-theory (enable member-equal (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(local (defthmd s03-the-defined-saturation-issue-word-is-unchanged-at-64-bits
  (implies (unsigned-byte-p 64 word) (equal (4vec-concat 64 word 0) word))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-the-layer-saturation-issue-port-uses-the-selected-saved-a-word
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (word (s03-head-contact "a_operand" pre)))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(9 66)) (unsigned-byte-p 64 word))
      (equal (s03-head-contact "arg0" pre) word)))
  :hints (("Goal"
           :use (stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                 (:instance s03-layer-saturation-selects-the-physical-a-latch-as-its-first-operand
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-operand-outputs)
                                        s03-the-defined-saturation-issue-word-is-unchanged-at-64-bits
                                        member-equal (:e svar) (:e natp) (:e <) (:e equal)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-two-released-layer-saturation-intake-clocks-carry-the-physical-quotient-to-issue
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (start (list 1 0 pc 0 lane 0 0 ell pos limit))
       (ready (list 1 0 pc 2 lane 0 0 ell pos limit))
       (quotient (nth 2 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(9 66)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (unsigned-byte-p 64 quotient))
      (and (equal (s03-pre-head-saved-cursor waited) ready) (s14-progress-domain ready)
           (equal (car (s14-progress-decode pc pos)) 10)
           (equal (s03-head-contact "arg0" issue) quotient))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 s03-both-layer-saturation-instructions-decode-to-the-simple-saturation-operation
                 (:instance s03-one-released-layer-saturation-intake-clock-exposes-the-fetch-inputs-and-next-age
                            (age 0) (pin fetch-pin))
                 (:instance s03-one-released-layer-saturation-intake-clock-exposes-the-fetch-inputs-and-next-age
                            (age 1) (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 stories260k-fit03-the-two-layer-normalization-intake-clocks-supply-the-physical-sum-denominator-and-accumulator-issue-operands
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (i lane) (j 0) (k 0) (pin issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 (:instance s03-the-layer-saturation-issue-port-uses-the-selected-saved-a-word
                            (env (s03-source-edge-environment (mv-nth 0 (s03-work-edge
                                    (s03-source-edge-environment (mv-nth 0 (s03-work-edge
                                      (s03-source-edge-environment prior fetch-pin common))) wait-pin common)))
                                   issue-pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth len true-listp car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e equal) (:e <) (:e unsigned-byte-p))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
