(in-package "SV")
(include-book "source-layer-normalization-divide-edge"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-layer-divider-clock-before-retirement-advances-the-configured-state-in-the-same-lane
  (b* ((entry (list 1 0 pc age lane 0 0 ell pos limit))
       (end (list 1 0 pc (1+ age) lane 0 0 ell pos limit))
       (next (mv-nth 0 (s03-configured-source-edge prior pin common)))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (< age 127) (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-divider-scalar-inputs-match-p (1+ age) next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state (1+ age) x d cold)))))
  :hints (("Goal"
           :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins pin))
                 (:instance stories260k-fit03-a-released-layer-rms-divider-edge-advances-the-reference-engine-and-the-actual-cursor
                            (pins pin)))
           :in-theory (union-theories '(acl2::commutativity-of-+ (:e equal) (:e <)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-released-layer-divider-clocks (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-released-layer-divider-clocks (cdr pins) next common (+ 1 age))))))

(local (defthmd s03-a-nonempty-proper-layer-divider-prefix-increases-the-age-within-127
  (implies (and (natp age) (consp pins) (<= (+ age (len pins)) 127))
    (and (< age 127) (natp (+ 1 age))
         (<= (+ (+ 1 age) (len (cdr pins))) 127)
         (equal (+ (+ 1 age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))))

(defthm stories260k-fit03-each-released-prefix-of-a-layer-rms-divider-slot-reaches-the-mathematical-state-before-retirement
  (b* ((end-age (+ age (len pins)))
       (entry (list 1 0 pc age lane 0 0 ell pos limit))
       (end (list 1 0 pc end-age lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (cold (s14-div-cold iter neg zero divisor shift q remn value fault)))
    (implies (and (member-equal pc '(8 65)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (natp age) (<= end-age 127)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-div-idle-inputsp iter neg zero divisor shift q remn value fault x d)
                  (signed-byte-p 48 d) (posp d) (unsigned-byte-p 64 x)
                  (s03-final-divider-scalar-inputs-match-p age prior x d)
                  (equal (s03-iterative-engine-saved :divider prior) (s14-div-slot-state age x d cold)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-divider-scalar-inputs-match-p end-age next x d)
           (equal (s03-iterative-engine-saved :divider next) (s14-div-slot-state end-age x d cold)))))
  :hints (("Goal" :induct (s03-follow-released-layer-divider-clocks pins prior common age)
           :in-theory (union-theories '(s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p
                                        (:induction s03-follow-released-layer-divider-clocks)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-proper-layer-divider-prefix-increases-the-age-within-127
                 (:instance s03-a-layer-divider-clock-before-retirement-advances-the-configured-state-in-the-same-lane
                            (pin (car pins))))))
  :rule-classes nil)
