(in-package "SV")
(include-book "source-final-normalization-root-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-activation-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-final-root-configured-clock-uses-the-exact-work-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common)))
         (mv-nth 0 (s03-configured-source-edge prior pin common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(local (defthmd s03-a-final-root-clock-before-consume-advances-its-state-and-age-under-release-and-no-cancel
  (b* ((cursor (list 1 0 93 age lane 0 0 0 pos pos))
       (next-cursor (list 1 0 93 (1+ age) lane 0 0 0 pos pos))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (< age 127) (unsigned-byte-p 6 probe)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-pre-head-saved-cursor next) next-cursor) (s14-progress-domain next-cursor)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (s03-final-root-scalar-input-matches-p (1+ age) next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) radicand cold)))))
  :hints (("Goal"
           :use (s03-the-final-root-configured-clock-uses-the-exact-work-successor
                 (:instance stories260k-fit03-a-released-final-root-edge-preserves-the-radicand-and-advances-the-engine-and-physical-cursor
                            (pins pin))
                 (:instance stories260k-fit03-every-released-final-normalization-clock-frames-each-physical-activation-word
                            (pc 93) (pins pin)))
           :in-theory (union-theories '(s03-final-normalization-cursor-successor (:e member-equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-the-physical-root-prefix-with-its-mathematical-age (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-physical-root-prefix-with-its-mathematical-age (cdr pins) next common (1+ age))))))

(local (defthm s03-each-proper-root-prefix-clock-is-before-terminal-age
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 127)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-uncancelled-final-root-prefix-reaches-its-physical-age-and-mathematical-state
  (b* ((cursor (list 1 0 93 age lane 0 0 0 pos pos))
       (next (s03-service-state-after-pins pins prior common))
       (end-age (+ age (len pins)))
       (end-cursor (list 1 0 93 end-age lane 0 0 0 pos pos))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (natp age) (<= end-age 127) (unsigned-byte-p 6 probe) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-pre-head-saved-cursor next) end-cursor)
           (s14-progress-domain end-cursor)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (s03-final-root-scalar-input-matches-p end-age next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state end-age radicand cold)))))
  :hints (("Goal" :induct (s03-follow-the-physical-root-prefix-with-its-mathematical-age pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-the-physical-root-prefix-with-its-mathematical-age)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-each-proper-root-prefix-clock-is-before-terminal-age
                 (:instance s03-a-final-root-clock-before-consume-advances-its-state-and-age-under-release-and-no-cancel
                            (pin (car pins))))))
  :rule-classes nil)
