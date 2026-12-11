(in-package "SV")
(include-book "source-pre-head-product-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-wide-product-prefix-controls-p (pins prior common age op a b c)
  (if (endp pins) t
    (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
         ((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-wide-product-slot-controls-p pre age op)
           (implies (equal age 2) (s03-wide-product-argument-words-p pre op a b c))
           (s03-wide-product-prefix-controls-p (cdr pins) next common (1+ age) op a b c)))))

(local (defthm s03-each-wide-product-work-clock-has-an-age-from-two-through-six
  (implies (and (natp age) (<= 2 age) (< age 7))
    (member-equal age '(2 3 4 5 6)))
  :hints (("Goal" :in-theory (enable natp member-equal)))
  :rule-classes nil))

(local (defthmd s03-one-wide-product-clock-establishes-its-successor-stage
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (after (mv-nth 0 (s03-configured-source-edge prior pin common))))
    (implies (and (natp age) (<= 2 age) (< age 7) (unsigned-byte-p 64 a)
                  (s03-wide-product-stage-p age prior op a b c)
                  (s03-wide-product-slot-controls-p pre age op)
                  (implies (equal age 2) (s03-wide-product-argument-words-p pre op a b c)))
      (s03-wide-product-stage-p (1+ age) after op a b c)))
  :hints (("Goal"
           :cases ((equal age 2) (equal age 3) (equal age 4) (equal age 5) (equal age 6))
           :use (s03-each-wide-product-work-clock-has-an-age-from-two-through-six
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-the-wide-product-issue-clock-establishes-the-saved-operand-stage (pins pin))
                 (:instance stories260k-fit03-the-wide-multiply-clock-establishes-the-saved-product-stage (pins pin))
                 (:instance stories260k-fit03-the-wide-accumulate-clock-saves-the-selected-reference-product-operation (pins pin))
                 (:instance stories260k-fit03-the-two-wide-product-hold-clocks-preserve-the-saved-operation-result (pins pin)))
           :in-theory (union-theories '(natp member-equal (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-current-wide-product-age-is-strictly-before-retirement-in-a-nonempty-prefix
  (implies (and (consp pins) (natp age) (<= 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= 2 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-the-wide-product-registers-follow-the-measured-prefix-from-issue-to-retirement
  (implies (and (natp age) (<= 2 age) (<= (+ age (len pins)) 7) (unsigned-byte-p 64 a)
                (s03-wide-product-stage-p age prior op a b c)
                (s03-wide-product-prefix-controls-p pins prior common age op a b c))
    (s03-wide-product-stage-p (+ age (len pins)) (s03-service-state-after-pins pins prior common) op a b c))
  :hints (("Goal" :induct (s03-wide-product-prefix-controls-p pins prior common age op a b c)
           :in-theory (union-theories '(s03-wide-product-prefix-controls-p s03-service-state-after-pins
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-the-current-wide-product-age-is-strictly-before-retirement-in-a-nonempty-prefix
                 (:instance s03-one-wide-product-clock-establishes-its-successor-stage (pin (car pins))))))
  :rule-classes nil)

(local (defthmd s03-a-wide-product-issue-has-no-saved-pipeline-prerequisite
  (s03-wide-product-stage-p 2 prior op a b c)
  :hints (("Goal" :in-theory (enable s03-wide-product-stage-p)))))

(defthm stories260k-fit03-the-complete-wide-product-slot-retires-the-reference-result-for-fitting-operands
  (b* ((a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z))
       (prior (s03-service-state-after-pins issue-and-work initial common))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior retire-pin common)))))
    (implies (and (s03-wide-reference-operands-fit-p op x y z)
                  (equal (len issue-and-work) 5)
                  (s03-wide-product-prefix-controls-p issue-and-work initial common 2 op a b c)
                  (s03-wide-product-slot-controls-p pre 7 op))
      (equal (s03-head-contact "result" pre)
             (loghead 64 (acl2::tp-value (nth op *s14-operation-order*) (list (list nil x) (list nil y) (list nil z)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-wide-product-pipeline-word-denotes-the-reference-of-the-signed-fitting-operands
                            (a x) (b y) (c z))
                 (:instance s03-a-wide-product-issue-has-no-saved-pipeline-prerequisite
                            (prior initial) (a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z)))
                 (:instance stories260k-fit03-the-wide-product-registers-follow-the-measured-prefix-from-issue-to-retirement
                            (pins issue-and-work) (prior initial) (age 2)
                            (a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z)))
                 (:instance stories260k-fit03-wide-product-retirement-selects-the-saved-operation-result
                            (prior (s03-service-state-after-pins issue-and-work initial common)) (pins retire-pin)
                            (a (loghead 64 x)) (b (loghead 64 y)) (c (loghead 64 z))))
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead
                                        (:e nfix) (:e natp) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
