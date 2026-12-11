(in-package "SV")
(include-book "source-layer-normalization-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-divider-ports-proof"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-divider-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-layer-divide-rows-use-op-nine-and-advance-the-age-or-the-instruction
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(8 65))
                (unsigned-byte-p 7 age) (unsigned-byte-p 10 lane) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (and (equal (car (s14-progress-decode pc pos)) 9)
         (equal (cadr (s14-progress-row (list 1 0 pc age lane 0 0 ell pos limit) 91))
                (if (equal age 127) (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)
                  (list 1 0 pc (+ age 1) lane 0 0 ell pos limit)))))
  :rule-classes nil))

(local (defthmd s03-the-valid-layer-divider-cursor-selects-the-opcode-and-successor
  (implies (and (member-equal pc '(8 65)) (s14-progress-domain (list 1 0 pc age lane 0 0 ell pos limit)))
    (and (equal (car (s14-progress-decode pc pos)) 9)
         (equal (cadr (s14-progress-row (list 1 0 pc age lane 0 0 ell pos limit) 91))
                (if (equal age 127) (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)
                  (list 1 0 pc (+ age 1) lane 0 0 ell pos limit)))))
  :hints (("Goal"
           :use (s03-the-layer-divide-rows-use-op-nine-and-advance-the-age-or-the-instruction
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit))))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-divider-fetch-contacts-are-the-three-measured-clock-fields
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane column live store))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-released-layer-divider-clock-exposes-the-engine-and-latch-controls
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 7 age) (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "rst_n" pre) 1)
           (equal (s03-head-contact "op" pre) 9)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use (s03-the-valid-layer-divider-cursor-selects-the-opcode-and-successor
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins) (i lane) (j 0) (k 0))
                 (:instance s03-the-layer-divider-fetch-contacts-are-the-three-measured-clock-fields
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (column 0) (live 1) (store (if (equal age 127) 1 0))))
           :in-theory (union-theories '(member-equal nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-rms-divider-recipe-selects-the-numerator-and-sign-extended-denominator
  (let ((arguments (svexlist-eval (s260-instruction-arguments 96) (s03-pre-head-operand-bindings pre))))
    (and (equal (car arguments) (4vec-concat 64 (s03-head-contact "a_operand" pre) 0))
         (equal (cadr arguments) (4vec-concat 64 (4vec-sign-ext 48 (s03-head-contact "den_operand" pre)) 0))))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(local (defthmd s03-the-layer-divider-operands-are-the-reference-numerator-and-signed-denominator
  (b* (((mv & pre &) (s03-work-edge env))
       (arguments (s03-measured-paths (s260-operand-outputs) pre)))
    (implies (member-equal (s03-head-contact "pc" pre) '(8 65))
      (and (equal (car arguments) (4vec-concat 64 (s03-head-contact "a_operand" pre) 0))
           (equal (cadr arguments) (4vec-concat 64 (4vec-sign-ext 48 (s03-head-contact "den_operand" pre)) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-actual-layer-normalization-issue-ports-select-the-operands-for-their-rms-instruction
                 (:instance s03-the-rms-divider-recipe-selects-the-numerator-and-sign-extended-denominator
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(member-equal (:e s03-layer-normalization-argument-role) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-layer-divider-holds-the-scalar-match-and-reads-the-matching-arguments-at-issue
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (member-equal pc '(8 65)) (unsigned-byte-p 7 age)
                  (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1))
                  (unsigned-byte-p 64 x) (signed-byte-p 48 d) (posp d)
                  (s03-final-divider-scalar-inputs-match-p age prior x d))
      (and (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (implies (equal age 2)
             (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
                  (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))))
  :hints (("Goal"
           :use (s03-the-final-divider-arguments-preserve-the-defined-bus-encodings
                 stories260k-fit03-a-layer-normalization-clock-latches-the-selected-defined-scalar-only-at-intake
                 s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
                 (:instance s03-the-layer-divider-operands-are-the-reference-numerator-and-signed-denominator
                            (env (s03-source-edge-environment prior pins common))))
           :cases ((equal age 0) (equal age 2))
           :in-theory (e/d (s03-final-divider-scalar-inputs-match-p s03-normalization-scalars
                            (:e s260-operand-outputs) s03-measured-paths s03-head-contact
                            unsigned-byte-p integer-range-p)
                           (s03-work-edge s03-saved-scalar-words svex-env-lookup mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-measured-layer-divider-handshake-advances-the-engine-without-a-fault
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (equal (car pins) 1) (unsigned-byte-p 7 age)
                  (equal (s03-head-contact "op" pre) 9)
                  (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
                  (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 9))
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (posp d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold))
                  (implies (equal age 2)
                    (and (equal (4vec-concat 64 (s03-head-contact "arg0" pre) 0) x)
                         (equal (4vec-concat 64 (s03-head-contact "arg1" pre) 0) d))))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (+ 1 age) x d cold)))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-divider-step-advances-the-mathematical-slot-with-only-the-issue-operands-fixed
                 stories260k-fit03-the-canonical-physical-divider-is-ready-at-issue-and-valid-without-fault-at-retirement
                 (:instance s03-the-final-divider-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pins common))))
           :cases ((equal age 2) (equal age 127))
           :in-theory (union-theories '(posp (:e <) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonfaulting-layer-divider-clock-reaches-a-valid-source-successor
  (b* ((cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (end (if (equal age 127) (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)
              (list 1 0 pc (+ age 1) lane 0 0 ell pos limit))))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                 (:instance s14-no-stall-on-a-nonfaulting-running-clock (i lane) (j 0) (k 0) (status 91))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 s03-the-valid-layer-divider-cursor-selects-the-opcode-and-successor)
           :in-theory (set-difference-theories
                        (union-theories '(s14-progress-preserved member-equal len true-listp nth car-cons cdr-cons
                                          (:e unsigned-byte-p) (:e zp) (:e equal) (:e <) (:e binary-+))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-layer-rms-divider-edge-advances-the-reference-engine-and-the-actual-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (end (if (equal age 127) (list 1 0 (+ pc 1) 0 lane 0 0 ell pos limit)
              (list 1 0 pc (+ age 1) lane 0 0 ell pos limit)))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use (s03-a-released-layer-divider-clock-exposes-the-engine-and-latch-controls
                 s03-the-layer-divider-holds-the-scalar-match-and-reads-the-matching-arguments-at-issue
                 s03-the-measured-layer-divider-handshake-advances-the-engine-without-a-fault
                 s03-a-nonfaulting-layer-divider-clock-reaches-a-valid-source-successor)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
