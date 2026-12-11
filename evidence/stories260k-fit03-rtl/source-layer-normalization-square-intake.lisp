(in-package "SV")
(include-book "source-layer-normalization-product-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-activation-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-layer-scalar-fetch-gates-project-the-measured-memory-clock-fields
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane column live store))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-released-layer-square-clock-follows-the-saved-cursor-and-exposes-the-two-fetch-cuts
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (end (list 1 0 pc (1+ age) lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(3 60)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (< age 7)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane 0 1 0))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin pins) (i lane) (j 0) (k 0))
                 s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (i lane) (j 0) (k 0))
                 (:instance s03-the-layer-scalar-fetch-gates-project-the-measured-memory-clock-fields
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (column 0) (live 1) (store 0)))
           :in-theory (union-theories '(member-equal nth len true-listp car-cons cdr-cons
                                        (:e s03-layer-normalization-product-opcode) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-square-reference-ports-encode-the-saved-sum-and-signed-activation
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (s03-head-contact "pc" pre)))
    (implies (and (member-equal pc '(3 60)) (signed-byte-p 48 sum) (signed-byte-p 16 x)
                  (equal (s03-head-contact "ss_operand" pre) (loghead 48 sum))
                  (equal (s03-head-contact "x_q" pre) (loghead 16 x)))
      (and (s03-wide-reference-operands-fit-p 6 sum x x)
           (s03-wide-product-argument-words-p pre 6 (loghead 64 sum) (loghead 64 x) (loghead 64 x)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-layer-rms-product-issue-carries-encoded-reference-operands
                            (gain 0) (acc 0)))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role)
                                        s03-normalization-product-fetched-operands-p
                                        s03-normalization-product-reference-inputs
                                        car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-encoded-layer-square-intake-words-fit-their-physical-buses
  (and (unsigned-byte-p 16 (loghead 16 x)) (unsigned-byte-p 48 (loghead 48 sum)))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-two-layer-square-intake-clocks-bring-the-actual-sum-and-signed-activation-to-the-issued-mac
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (issue-env (s03-source-edge-environment after-wait issue-pin common))
       (issue (mv-nth 1 (s03-work-edge issue-env)))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (issue-cursor (list 1 0 pc 2 lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(3 60)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (unsigned-byte-p 6 lane) (signed-byte-p 16 x) (signed-byte-p 48 sum)
                  (equal (nth 0 (s03-normalization-scalars t prior)) (loghead 48 sum))
                  (equal (s03-physical-pre-normalization-x-word lane prior) (loghead 16 x)))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue-cursor) (s14-progress-domain issue-cursor)
           (s03-wide-reference-operands-fit-p 6 sum x x)
           (s03-wide-product-argument-words-p issue 6 (loghead 64 sum) (loghead 64 x) (loghead 64 x)))))
  :hints (("Goal"
           :use (s03-the-encoded-layer-square-intake-words-fit-their-physical-buses
                 (:instance s03-a-released-layer-square-clock-follows-the-saved-cursor-and-exposes-the-two-fetch-cuts
                            (age 0) (pins fetch-pin))
                 (:instance s03-a-released-layer-square-clock-follows-the-saved-cursor-and-exposes-the-two-fetch-cuts
                            (age 1) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-a-released-layer-square-clock-follows-the-saved-cursor-and-exposes-the-two-fetch-cuts
                            (age 2) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 stories260k-fit03-two-layer-square-or-gain-intake-clocks-deliver-the-selected-activation-to-the-physical-issue
                 stories260k-fit03-the-two-layer-normalization-intake-clocks-supply-the-physical-sum-denominator-and-accumulator-issue-operands
                 (:instance s03-the-layer-square-reference-ports-encode-the-saved-sum-and-signed-activation
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                     wait-pin common))) issue-pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons
                                          (:e equal) (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
