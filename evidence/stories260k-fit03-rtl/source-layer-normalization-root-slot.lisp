(in-package "SV")
(include-book "source-layer-normalization-root-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-root-writeback"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-root-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-a-root-instruction-advances-its-age-or-enters-the-next-instruction
  (b* ((cursor (list 1 0 pc age 0 0 0 ell pos limit)))
    (implies (and (unsigned-byte-p 8 pc) (member-equal pc '(5 62))
                  (unsigned-byte-p 7 age) (unsigned-byte-p 3 ell)
                  (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
      (equal (cadr (s14-progress-row cursor 91))
             (if (eql age 127) (list 1 0 (+ pc 1) 0 0 0 0 ell pos limit)
               (list 1 0 pc (1+ age) 0 0 0 ell pos limit)))))
  :rule-classes nil))

(local (defthmd s03-a-layer-root-clock-preserves-each-physical-input-activation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-equal pc '(5 62)) (unsigned-byte-p 6 probe)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-physical-pre-normalization-x-word probe next)
             (s03-physical-pre-normalization-x-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (i 0) (j 0) (k 0))
                 (:instance stories260k-fit03-the-live-pre-head-activation-bank-reads-and-writes-only-the-selected-lanes
                            (pins pin) (lane 0) (column 0) (store (if (equal age 127) 1 0))))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons member-equal
                                          (:e zp) (:e binary-+) (:e equal) (:e <) (:e bitp) (:e unsigned-byte-p))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defun s03-follow-released-layer-root-clocks (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-released-layer-root-clocks (cdr pins) next common (1+ age))))))

(local (defthm s03-proper-layer-root-prefixes-stay-before-the-consume-edge
  (implies (and (natp age) (consp pins) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (+ 1 age))
         (equal (+ (+ 1 age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(local (defthmd s03-a-released-prefix-of-layer-root-clocks-reaches-the-exact-mathematical-root-state
  (b* ((next (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (start (list 1 0 pc age 0 0 0 ell pos limit))
       (end (list 1 0 pc end-age 0 0 0 ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (natp age) (<= end-age 127) (unsigned-byte-p 6 probe)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-root-scalar-input-matches-p end-age next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state end-age radicand cold))
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal" :induct (s03-follow-released-layer-root-clocks pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-released-layer-root-clocks))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-proper-layer-root-prefixes-stay-before-the-consume-edge
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 s03-a-root-instruction-advances-its-age-or-enters-the-next-instruction
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance stories260k-fit03-a-released-layer-root-clock-follows-the-physical-engine-and-reference-cursor
                            (pin (car pins)))
                 (:instance s03-a-layer-root-clock-preserves-each-physical-input-activation (pin (car pins))))
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp len natp nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp len natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-layer-root-consume-clock-retires-the-reference-and-advances-to-gain
  (b* ((next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (start (list 1 0 pc 127 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 1) 0 0 0 0 ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 6 probe)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p 127 prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state 127 radicand cold)))
      (and (equal (nth 1 (s03-normalization-scalars t next))
                  (acl2::tp-value :isqrt (list (list :immediate radicand))))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state 128 radicand cold)))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 127 0 0 0 ell pos limit)))
                 (:instance s03-a-root-instruction-advances-its-age-or-enters-the-next-instruction (age 127))
                 (:instance s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches (age 127))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-layer-root-clock-follows-the-physical-engine-and-reference-cursor (age 127))
                 (:instance stories260k-fit03-a-released-layer-root-retirement-writes-the-reference-integer-root-to-the-physical-denominator
                            (rad radicand) (pins pin))
                 (:instance s03-a-layer-root-clock-preserves-each-physical-input-activation (age 127)))
           :in-theory (set-difference-theories
                        (union-theories '(nth len true-listp car-cons cdr-cons (:e zp) (:e binary-+)
                                          (:e equal) (:e <) (:e unsigned-byte-p))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-the-128-released-layer-root-clocks-retire-the-reference-denominator-and-preserve-the-activations
  (b* ((next (s03-service-state-after-pins pins prior common))
       (start (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 1) 0 0 0 0 ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain start)
                  (equal (s03-pre-head-saved-cursor prior) start)
                  (true-listp pins) (equal (len pins) 128) (unsigned-byte-p 6 probe)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p 0 prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) cold))
      (and (equal (nth 1 (s03-normalization-scalars t next))
                  (acl2::tp-value :isqrt (list (list :immediate radicand))))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next)))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 127))
                 (:instance s03-a-single-uncancelled-source-pin-retires-at-the-measured-clock
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (nthcdr 127 pins)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pins (car (nthcdr 127 pins))))
                 (:instance s03-a-released-prefix-of-layer-root-clocks-reaches-the-exact-mathematical-root-state
                            (age 0) (pins (take 127 pins)))
                 (:instance s03-the-measured-layer-root-consume-clock-retires-the-reference-and-advances-to-gain
                            (prior (s03-service-state-after-pins (take 127 pins) prior common))
                            (pin (car (nthcdr 127 pins))))
                 (:instance s03-the-consumed-reference-root-result-is-a-typed-idle-source-engine
                            (rad radicand) (cold (s14-root-cold iter shift remn root value fault))))
           :in-theory (union-theories '(s14-root-slot-state s14-root-idle-inputsp
                                        (:e natp) (:e <) (:e equal) (:e binary-+) (:e unary--)
                                        (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
