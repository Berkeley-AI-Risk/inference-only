(in-package "SV")
(include-book "source-final-normalization-scalar-product-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-wide-product-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-radicand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-nonempty-released-normalization-work-prefix-has-a-released-first-clock
  (let ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))))
    (implies (and (equal (len pins) 5) (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (car (car pins)) 1) (equal (s03-head-contact "cancel" pre) 0))))
  :hints (("Goal"
           :expand ((s03-released-uncancelled-core-pin-prefix-p pins prior common))
           :in-theory (union-theories '(len endp (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-reference-scalar-scale-product-selects-the-constant-512
  (equal (acl2::tp-value :mul (list (list nil operand) (list nil 512) (list nil 0)))
         (acl2::s14-m1-op :mul operand 512 0))
  :hints (("Goal" :in-theory (enable acl2::tp-value acl2::s14-m1-op)))))

(defthm stories260k-fit03-the-complete-released-bias-and-scale-slots-store-the-exact-reference-radicand-or-scaled-numerator
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (before-retire (s03-service-state-after-pins work after-wait common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common)))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (expected (s03-final-normalization-cursor-successor pc 7 lane pos))
       (values (s03-normalization-scalars t prior))
       (outputs (s03-normalization-scalars t next))
       (radicand (acl2::s14-m1-op :mac 10737 operand 256)))
    (implies (and (member-equal pc '(92 95))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work after-wait common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0)
                  (if (equal pc 92)
                      (and (acl2::s14-integer-between operand 0 68719476736)
                           (equal (nth 0 values) operand))
                    (and (signed-byte-p 47 operand) (equal (nth 2 values) (loghead 64 operand)))))
      (and (if (equal pc 92)
               (and (equal (nth 1 outputs) radicand) (unsigned-byte-p 45 radicand))
             (equal (nth 2 outputs) (loghead 64 (acl2::s14-m1-op :mul operand 512 0))))
           (equal (s03-pre-head-saved-cursor next) expected)
           (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-a-nonempty-released-normalization-work-prefix-has-a-released-first-clock
                            (pins work)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common)))))
                 (:instance stories260k-fit03-the-released-bias-and-scale-intake-clocks-supply-the-saved-scalar-and-reference-literals
                            (issue-pin (car work)))
                 (:instance acl2::stories260k-fit03-the-reference-biased-square-sum-fits-the-physical-root-input-with-no-truncation
                            (acl2::sum operand))
                 s03-the-reference-scalar-scale-product-selects-the-constant-512
                 (:instance stories260k-fit03-each-complete-final-normalization-wide-product-retires-its-reference-word-to-the-physical-scalar
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                       wait-pin common))))
                            (pins work)
                            (x (if (equal pc 92) 10737 operand))
                            (y (if (equal pc 92) operand 512))
                            (z (if (equal pc 92) 256 0))))
           :cases ((equal pc 92))
           :in-theory (union-theories '(s03-normalization-product-reference-inputs
                                        acl2::s14-integer-between member-equal car-cons cdr-cons
                                        (:e s03-final-normalization-opcode) (:e nth) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
