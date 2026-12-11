(in-package "SV")
(include-book "source-layer-normalization-product-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-layer-gain-scale-retirement-enters-division-in-the-same-lane
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(7 64))
                (unsigned-byte-p 10 lane) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
           (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-the-layer-scale-scalar-fetch-probe-selects-the-live-memory-clock
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane 0 1 0))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-released-layer-scale-clock-exposes-the-selected-scalar-fetch-and-next-age
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (after (list 1 0 pc (1+ age) lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(7 64)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (< age 7)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (i lane) (j 0) (k 0))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (i lane) (j 0) (k 0) (pins pin))
                 (:instance s03-the-layer-scale-scalar-fetch-probe-selects-the-live-memory-clock
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
           :in-theory (union-theories '(member-equal nth len true-listp car-cons cdr-cons
                                        (:e s03-layer-normalization-product-opcode)
                                        (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-scale-issue-multiplies-the-saved-signed-scalar-by-512
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (member-equal (s03-head-contact "pc" pre) '(7 64))
                  (signed-byte-p 47 operand)
                  (equal (s03-head-contact "a_operand" pre) (loghead 64 operand)))
      (and (s03-wide-reference-operands-fit-p 5 operand 512 0)
           (s03-wide-product-argument-words-p pre 5 (loghead 64 operand) 512 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-layer-rms-product-issue-carries-encoded-reference-operands
                            (x 0) (gain 0) (sum 0) (acc operand)))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role)
                                        s03-normalization-product-fetched-operands-p
                                        s03-normalization-product-reference-inputs
                                        (:e loghead) (:e equal) (:e signed-byte-p) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-valid-layer-scale-cursor-selects-the-multiply-and-the-next-division-slot
  (implies (and (member-equal pc '(7 64)) (s14-progress-domain (list 1 0 pc 0 lane 0 0 ell pos limit)))
    (and (equal (car (s14-progress-decode pc pos)) 5)
         (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
                (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit))))
  :hints (("Goal"
           :use (s03-layer-gain-scale-retirement-enters-division-in-the-same-lane
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit))))
           :in-theory (union-theories '(len true-listp nth member-equal car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e s03-layer-normalization-product-opcode))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-scale-issue-observes-the-saved-instruction-number
  (equal (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
         (caddr (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :use s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-scale-numerator-is-an-encoded-64-bit-word
  (unsigned-byte-p 64 (loghead 64 operand))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (defthmd s03-two-released-layer-scale-intake-clocks-route-the-saved-product-to-issue
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (issue (mv-nth 1 (s03-work-edge (s03-source-edge-environment waited issue-pin common))))
       (start (list 1 0 pc 0 lane 0 0 ell pos limit))
       (ready (list 1 0 pc 2 lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(7 64)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (signed-byte-p 47 operand)
                  (equal (nth 2 (s03-normalization-scalars t prior)) (loghead 64 operand)))
      (and (s14-progress-domain ready) (equal (s03-pre-head-saved-cursor waited) ready)
           (s03-wide-reference-operands-fit-p 5 operand 512 0)
           (s03-wide-product-argument-words-p issue 5 (loghead 64 operand) 512 0))))
  :hints (("Goal"
           :use (s03-the-layer-scale-numerator-is-an-encoded-64-bit-word
                 (:instance s03-a-released-layer-scale-clock-exposes-the-selected-scalar-fetch-and-next-age
                            (age 0) (pin fetch-pin))
                 (:instance s03-a-released-layer-scale-clock-exposes-the-selected-scalar-fetch-and-next-age
                            (age 1) (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-the-layer-scale-issue-observes-the-saved-instruction-number
                            (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 stories260k-fit03-the-two-layer-normalization-intake-clocks-supply-the-physical-sum-denominator-and-accumulator-issue-operands
                 (:instance s03-the-layer-scale-issue-multiplies-the-saved-signed-scalar-by-512
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                     wait-pin common))) issue-pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-scaling-the-saved-product-by-512-is-the-reference-multiply-transaction
  (equal (acl2::tp-value (nth 5 *s14-operation-order*) (list (list nil operand) (list nil 512) (list nil 0)))
         (acl2::s14-m1-op :mul operand 512 0))
  :hints (("Goal" :in-theory (union-theories '(acl2::s14-m1-op acl2::tp-value nth car-cons cdr-cons
                                             (:e nth) (:e zp) (:e binary-+) (:e equal))
                                            (theory 'minimal-theory))))))

(defthm stories260k-fit03-eight-released-layer-scale-clocks-retire-the-signed-numerator-for-division
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (member-equal pc '(7 64)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (signed-byte-p 47 operand)
                  (equal (nth 2 (s03-normalization-scalars t prior)) (loghead 64 operand)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 2 (s03-normalization-scalars t next)) (loghead 64 (acl2::s14-m1-op :mul operand 512 0)))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 s03-a-valid-layer-scale-cursor-selects-the-multiply-and-the-next-division-slot
                 (:instance s03-two-released-layer-scale-intake-clocks-route-the-saved-product-to-issue
                            (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (car (take 5 (cddr pins)))))
                 s03-scaling-the-saved-product-by-512-is-the-reference-multiply-transaction
                 (:instance stories260k-fit03-a-complete-layer-wide-product-retires-the-correct-reference-word-to-the-physical-destination
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))
                            (x operand) (y 512) (z 0))
                 (:instance stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
                            (age 0)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons
                                          (:e s03-layer-normalization-product-opcode) (:e <) (:e eq)
                                          (:e equal) (:e natp) (:e zp) (:e binary-+) (:e loghead)
                                          (:e unsigned-byte-p))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
