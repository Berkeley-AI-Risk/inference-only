(in-package "SV")
(include-book "source-layer-normalization-root-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-fast-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-layer-root-progress-row-keeps-its-pc-before-retirement
  (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(5 62))
                (unsigned-byte-p 7 age) (< age 127) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (equal (cadr (s14-progress-row (list 1 0 pc age 0 0 0 ell pos limit) 91))
           (list 1 0 pc (1+ age) 0 0 0 ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-an-idle-divider-holds-on-a-released-layer-root-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit))
       (regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-typed-idle-engine-p :divider regs)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-iterative-engine-saved :divider next) regs)))
  :hints (("Goal"
           :use (s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches
                 (:instance stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers
                            (engine :divider) (pins pin)))
           :in-theory (union-theories '(s03-iterative-opcode (:e bitp) (:e equal) (:e unsigned-byte-p) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-layer-root-clocks-and-advance-age (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-layer-root-clocks-and-advance-age (cdr pins) next common (1+ age))))))

(local (defthmd s03-a-nonempty-layer-root-prefix-uses-its-first-clock-before-retirement
  (implies (and (natp age) (consp pins) (<= (+ age (len pins)) 128))
    (and (<= age 127) (natp (+ 1 age))
         (implies (consp (cdr pins)) (< age 127))
         (<= (+ (1+ age) (len (cdr pins))) 128)))
  :hints (("Goal" :in-theory (enable len)))))

(local (defthmd s03-the-layer-root-prefix-with-no-remaining-clocks-returns-the-saved-state
  (implies (not (consp pins))
    (equal (s03-service-state-after-pins pins prior common) prior))
  :hints (("Goal" :in-theory (enable s03-service-state-after-pins endp)))))

(defthm stories260k-fit03-released-layer-root-clocks-preserve-a-typed-idle-divider-through-retirement
  (b* ((after (s03-service-state-after-pins pins prior common))
       (start (list 1 0 pc age 0 0 0 ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault))
       (div-regs (s03-iterative-engine-saved :divider prior)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (natp age) (<= (+ age (len pins)) 128)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold))
                  (s03-typed-idle-engine-p :divider div-regs))
      (equal (s03-iterative-engine-saved :divider after) div-regs)))
  :hints (("Goal"
           :induct (s03-follow-layer-root-clocks-and-advance-age pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-layer-root-clocks-and-advance-age))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :cases ((consp (cdr pins)))
           :use (s03-a-nonempty-layer-root-prefix-uses-its-first-clock-before-retirement
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 s03-the-layer-root-progress-row-keeps-its-pc-before-retirement
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance stories260k-fit03-a-released-layer-root-clock-follows-the-physical-engine-and-reference-cursor
                            (pin (car pins)))
                 (:instance s03-an-idle-divider-holds-on-a-released-layer-root-clock (pin (car pins))))
           :expand ((s03-service-state-after-pins pins prior common)
                    (s03-service-state-after-pins (cdr pins)
                     (mv-nth 0 (s03-configured-source-edge prior (car pins) common)) common))
           :in-theory (union-theories '(endp len natp nth car-cons cdr-cons (:type-prescription len)
                                        s03-the-layer-root-prefix-with-no-remaining-clocks-returns-the-saved-state
                                        (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp s03-the-layer-root-prefix-with-no-remaining-clocks-returns-the-saved-state)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
