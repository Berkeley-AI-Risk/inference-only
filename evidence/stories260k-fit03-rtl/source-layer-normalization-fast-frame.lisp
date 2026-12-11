(in-package "SV")
(include-book "source-layer-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defund s03-layer-root-preparation-row-p (pc lane)
  (or (member-equal pc '(3 60))
      (and (member-equal pc '(2 4 59 61)) (equal lane 0)))))

(local (defund s03-layer-root-preparation-row-successor (pc lane ell pos limit)
  (if (member-equal pc '(3 60))
      (s03-layer-square-scan-cursor pc (1+ lane) ell pos limit)
    (list 1 0 (+ pc 1) 0 0 0 0 ell pos limit))))

(local (defun s03-layer-fast-row-check-events (sites)
  (if (endp sites) nil
    (b* ((pc (car sites))
         (square (member-equal pc '(3 60)))
         (row (if square 'lane 0))
         (name (acl2::packn-pos (list 's03-check-layer-root-preparation-pc- pc) 's03-layer-fast-row-check-events)))
      (cons `(fgl::def-fgl-thm ,name
               (implies (and ,(if square '(unsigned-byte-p 6 lane) t)
                             (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
                 (and (not (member-equal (car (s14-progress-decode ,pc pos)) '(2 9 11)))
                      (equal (cadr (s14-progress-row (list 1 0 ,pc 7 ,row 0 0 ell pos limit) 91))
                             (s03-layer-root-preparation-row-successor ,pc ,row ell pos limit))))
               :rule-classes nil)
            (s03-layer-fast-row-check-events (cdr sites)))))))

(local (make-event (cons 'progn (s03-layer-fast-row-check-events '(2 3 4 59 60 61)))))

(local (defthmd s03-the-reference-clear-square-and-bias-rows-do-not-use-an-iterative-engine
  (b* ((op (car (s14-progress-decode pc pos)))
       (retiring (list 1 0 pc 7 lane 0 0 ell pos limit)))
    (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 6 lane)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (s03-layer-root-preparation-row-p pc lane))
      (and (< pc 98) (not (member-equal op '(2 9 11)))
           (equal (cadr (s14-progress-row retiring 91))
                  (s03-layer-root-preparation-row-successor pc lane ell pos limit)))))
  :hints (("Goal"
           :use (s03-check-layer-root-preparation-pc-2 s03-check-layer-root-preparation-pc-3
                 s03-check-layer-root-preparation-pc-4 s03-check-layer-root-preparation-pc-59
                 s03-check-layer-root-preparation-pc-60 s03-check-layer-root-preparation-pc-61)
           :in-theory (union-theories '(s03-layer-root-preparation-row-p member-equal (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-released-layer-clear-square-or-bias-row-retains-either-typed-idle-engine
  (b* ((entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (end (s03-layer-root-preparation-row-successor pc lane ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (s03-layer-root-preparation-row-p pc lane)
                  (unsigned-byte-p 6 lane) (member-eq engine '(:root :divider))
                  (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 lane 0 0 ell pos limit)))
                 s03-the-reference-clear-square-and-bias-rows-do-not-use-an-iterative-engine
                 (:instance stories260k-fit03-a-complete-released-fast-pre-head-instruction-preserves-either-idle-engine
                            (i lane) (j 0) (k 0)))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons (:e zp) (:e <) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-idle-engine-through-layer-square-rows (n lane pins prior common)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane pins prior)
    (s03-follow-idle-engine-through-layer-square-rows (1- n) (1+ lane) (nthcdr 8 pins)
      (s03-service-state-after-pins (take 8 pins) prior common) common))))

(local (defthm s03-a-layer-square-frame-prefix-uses-eight-clocks-per-lane-up-to-sixty-four
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane) (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 8 (* 8 n)) (equal (- (* 8 n) 8) (* 8 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-a-zero-row-layer-square-frame-window-contains-no-pins
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 8 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-layer-square-frame-cursor-is-the-current-lane-and-advances-at-retirement
  (implies (and (member-equal pc '(3 60)) (unsigned-byte-p 6 lane))
    (and (equal (s03-layer-square-scan-cursor pc lane ell pos limit) (list 1 0 pc 0 lane 0 0 ell pos limit))
         (equal (s03-layer-root-preparation-row-successor pc lane ell pos limit)
                (s03-layer-square-scan-cursor pc (+ 1 lane) ell pos limit))
         (s03-layer-root-preparation-row-p pc lane)))
  :hints (("Goal"
           :in-theory (enable s03-layer-square-scan-cursor s03-layer-root-preparation-row-p
                              s03-layer-root-preparation-row-successor unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-each-released-layer-square-row-frames-the-idle-iterative-engine-and-advances-the-scan
  (b* ((entry (s03-layer-square-scan-cursor pc lane ell pos limit))
       (end (s03-layer-square-scan-cursor pc (+ lane n) ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-equal pc '(3 60)) (natp n) (natp lane) (<= (+ lane n) 64)
                  (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) (* 8 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal" :induct (s03-follow-idle-engine-through-layer-square-rows n lane pins prior common)
           :in-theory (union-theories '((:induction s03-follow-idle-engine-through-layer-square-rows)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-layer-square-frame-prefix-uses-eight-clocks-per-lane-up-to-sixty-four
                 s03-the-layer-square-frame-cursor-is-the-current-lane-and-advances-at-retirement
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-a-released-layer-clear-square-or-bias-row-retains-either-typed-idle-engine (pins (take 8 pins)))))
          ("Subgoal *1/1"
           :use s03-a-zero-row-layer-square-frame-window-contains-no-pins
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:type-prescription len))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-all-528-released-layer-clear-square-and-bias-clocks-retain-either-typed-idle-engine
  (b* ((entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 3) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (regs (s03-iterative-engine-saved engine prior)))
    (implies (and (member-equal pc '(2 59)) (member-eq engine '(:root :divider))
                  (s03-typed-idle-engine-p engine regs)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 528)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-iterative-engine-saved engine next) regs)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 512) (pins (nthcdr 8 pins)) (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance s03-a-released-layer-clear-square-or-bias-row-retains-either-typed-idle-engine
                            (lane 0) (pins (take 8 pins)))
                 (:instance s03-each-released-layer-square-row-frames-the-idle-iterative-engine-and-advances-the-scan
                            (pc (+ pc 1)) (lane 0) (n 64) (pins (take 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 8 pins) prior common)))
                 (:instance s03-a-released-layer-clear-square-or-bias-row-retains-either-typed-idle-engine
                            (pc (+ pc 2)) (lane 0) (pins (nthcdr 512 (nthcdr 8 pins)))
                            (prior (s03-service-state-after-pins (take 512 (nthcdr 8 pins))
                                     (s03-service-state-after-pins (take 8 pins) prior common) common))))
           :in-theory (union-theories '(s03-layer-root-preparation-row-p s03-layer-root-preparation-row-successor
                                        s03-layer-square-scan-cursor
                                        member-equal (:e unsigned-byte-p) (:e natp) (:e <) (:e equal)
                                        (:e binary-+) (:e binary-*) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
