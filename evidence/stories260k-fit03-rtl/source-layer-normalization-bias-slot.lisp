(in-package "SV")
(include-book "source-layer-normalization-product-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-product-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-radicand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-layer-bias-slots-retire-to-their-own-root-instructions
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (member-equal pc '(4 61)))
    (equal (cadr (s14-progress-row (list 1 0 pc 7 0 0 0 ell pos limit) 91))
           (list 1 0 (1+ pc) 0 0 0 0 ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-a-layer-bias-slot-has-the-mac-opcode-and-its-retirement-enters-the-root
  (implies (and (member-equal pc '(4 61))
                (s14-progress-domain (list 1 0 pc age 0 0 0 ell pos limit)))
    (and (equal (car (s14-progress-decode pc pos)) 6)
         (equal (cadr (s14-progress-row (list 1 0 pc 7 0 0 0 ell pos limit) 91))
                (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))))
  :hints (("Goal"
           :use (s03-the-two-layer-bias-slots-retire-to-their-own-root-instructions
                 s03-layer-normalization-products-decode-as-wide-multiply-and-accumulate
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit))))
           :in-theory (union-theories '(member-equal len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e unsigned-byte-p)
                                        (:e s03-layer-normalization-product-opcode))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-bias-scalar-fetch-probes-are-the-corresponding-memory-clock-fields
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age lane column live store))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-released-layer-bias-fetch-advances-the-age-and-records-the-scalar-controls
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (entry (list 1 0 pc age 0 0 0 ell pos limit))
       (end (list 1 0 pc (1+ age) 0 0 0 ell pos limit)))
    (implies (and (member-equal pc '(4 61)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry) (< age 7)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use (s03-a-layer-bias-slot-has-the-mac-opcode-and-its-retirement-enters-the-root
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (i 0) (j 0) (k 0))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                            (pins pin) (i 0) (j 0) (k 0))
                 (:instance s03-the-bias-scalar-fetch-probes-are-the-corresponding-memory-clock-fields
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (lane 0) (column 0) (live 1) (store 0)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e equal) (:e bitp) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-measured-layer-bias-issue-uses-the-latched-sum-and-the-two-fitted-constants
  (let* ((pre (mv-nth 1 (s03-work-edge env)))
         (pc (s03-head-contact "pc" pre)))
    (implies (and (member-equal pc '(4 61)) (signed-byte-p 47 sum)
                  (equal (s03-head-contact "ss_operand" pre) (loghead 48 sum)))
      (and (s03-wide-reference-operands-fit-p 6 10737 sum 256)
           (s03-wide-product-argument-words-p pre 6 10737 (loghead 64 sum) 256))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-each-layer-rms-product-issue-carries-encoded-reference-operands
                            (x 0) (gain 0) (acc 0)))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role)
                                        s03-normalization-product-fetched-operands-p s03-normalization-product-reference-inputs
                                        car-cons cdr-cons (:e loghead) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-two-released-layer-bias-intake-clocks-prepare-the-fitted-mac
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (env (s03-source-edge-environment after-wait issue-pin common))
       (issue (mv-nth 1 (s03-work-edge env)))
       (entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 pc 2 0 0 0 ell pos limit)))
    (implies (and (member-equal pc '(4 61)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (acl2::s14-integer-between sum 0 68719476736)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum))
      (and (equal (s03-pre-head-saved-cursor after-wait) end) (s14-progress-domain end)
           (s03-wide-reference-operands-fit-p 6 10737 sum 256)
           (s03-wide-product-argument-words-p issue 6 10737 (loghead 64 sum) 256))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-reference-biased-square-sum-fits-the-physical-root-input-with-no-truncation
                            (acl2::sum sum))
                 (:instance s03-a-released-layer-bias-fetch-advances-the-age-and-records-the-scalar-controls
                            (age 0) (pin fetch-pin))
                 (:instance s03-a-released-layer-bias-fetch-advances-the-age-and-records-the-scalar-controls
                            (age 1) (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance s03-a-released-layer-bias-fetch-advances-the-age-and-records-the-scalar-controls
                            (age 2) (pin issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 stories260k-fit03-the-two-layer-normalization-intake-clocks-supply-the-physical-sum-denominator-and-accumulator-issue-operands
                 (:instance s03-the-measured-layer-bias-issue-uses-the-latched-sum-and-the-two-fitted-constants
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                     wait-pin common))) issue-pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-a-five-pin-layer-bias-work-phase-has-an-issue-pin
  (implies (equal (len work) 5) (consp work))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-eight-released-layer-bias-clocks-prepare-the-reference-radicand-and-frame-the-activation-bank
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (1+ pc) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (radicand (acl2::s14-m1-op :mac 10737 sum 256)))
    (implies (and (member-equal pc '(4 61)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 6 probe) (acl2::s14-integer-between sum 0 68719476736)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) radicand) (unsigned-byte-p 45 radicand)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal"
           :use (s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                 (:instance s03-a-layer-bias-slot-has-the-mac-opcode-and-its-retirement-enters-the-root (age 0))
                 (:instance acl2::stories260k-fit03-the-reference-biased-square-sum-fits-the-physical-root-input-with-no-truncation
                            (acl2::sum sum))
                 (:instance s03-a-five-pin-layer-bias-work-phase-has-an-issue-pin (work (take 5 (cddr pins))))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins (take 5 (cddr pins)))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common)))))
                 (:instance s03-two-released-layer-bias-intake-clocks-prepare-the-fitted-mac
                            (fetch-pin (car pins)) (wait-pin (cadr pins)) (issue-pin (car (take 5 (cddr pins)))))
                 (:instance stories260k-fit03-a-complete-layer-wide-product-retires-the-correct-reference-word-to-the-physical-destination
                            (lane 0) (x 10737) (y sum) (z 256)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
                                      (cadr pins) common))))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins)))))
                 (:instance stories260k-fit03-a-released-fast-slot-without-an-x-destination-frames-the-physical-activation-bank
                            (lane 0) (age 0)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal nth car-cons cdr-cons (:e s03-layer-normalization-product-opcode)
                                          (:e zp) (:e binary-+) (:e equal) (:e <) (:e natp)
                                          (:e unsigned-byte-p) (:e loghead))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
