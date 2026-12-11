(in-package "SV")
(include-book "source-sampler-timing-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-duration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-active-timing-countdown-is-positive-and-identifies-the-terminal-crossing
  (implies (and (member-equal phase '(1 2 3 4 5 6 7 8 9)) (unsigned-byte-p 9 row)
                (or (not (equal phase 7)) (unsigned-byte-p 6 index)))
    (and (posp (s03-sampler-clocks-left phase row index))
         (equal (equal (s03-sampler-clocks-left phase row index) 1)
                (and (equal phase 9) (equal row 511)))))
  :hints (("Goal" :in-theory (enable s03-sampler-clocks-left unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-active-timing-model-decreases-the-budget-with-possibly-unknown-unused-index
  (implies (and (member-equal phase '(1 2 3 4 5 6 7 8 9)) (unsigned-byte-p 9 row)
                (or (not (equal phase 7)) (unsigned-byte-p 6 index)))
    (b* (((list next-phase next-row next-index) (s03-sampler-timing-next phase row index))
         (left (s03-sampler-clocks-left phase row index)))
      (and (unsigned-byte-p 9 next-row)
           (equal (s03-sampler-clocks-left next-phase next-row next-index) (1- left))
           (if (equal left 1)
               (equal next-phase 0)
             (and (member-equal next-phase '(1 2 3 4 5 6 7 8 9))
                  (implies (equal next-phase 7) (unsigned-byte-p 6 next-index)))))))
  :hints (("Goal" :in-theory (enable s03-sampler-clocks-left s03-sampler-timing-next
                                      unsigned-byte-p integer-range-p)))))

(local (defthmd s03-released-isolated-sampler-edge-reduces-the-budget-and-is-ready-while-active
  (implies (s03-sampled-numeric-timing-cut-ready-p saved)
    (let ((next (s03-live-sampler-edge saved)) (left (s03-saved-local-sampler-clock-budget saved)))
      (and (posp left)
           (equal (s03-saved-local-sampler-clock-budget next) (1- left))
           (if (equal left 1)
               (equal (car next) 0)
             (s03-sampled-numeric-timing-cut-ready-p next)))))
  :hints (("Goal"
           :use (stories260k-fit03-actual-local-sampler-phase-row-and-product-index-follow-the-clock-budget
                 (:instance s03-active-timing-countdown-is-positive-and-identifies-the-terminal-crossing
                            (phase (car saved)) (row (cadr saved)) (index (nth 17 saved)))
                 (:instance s03-the-active-timing-model-decreases-the-budget-with-possibly-unknown-unused-index
                            (phase (car saved)) (row (cadr saved)) (index (nth 17 saved)))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*)))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-local-timing-state
                                        s03-saved-local-sampler-clock-budget s03-live-sampler-phase-p
                                        s03-live-sampler-edge cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge
  (let ((left (s03-saved-local-sampler-clock-budget saved)))
    (implies (and (natp clocks) (<= clocks left)
                  (s03-sampled-numeric-timing-cut-ready-p saved))
      (let ((after (s03-run-uninterrupted-sampler clocks saved)))
        (and (equal (s03-saved-local-sampler-clock-budget after) (- left clocks))
             (if (equal clocks left)
                 (equal (car after) 0)
               (s03-sampled-numeric-timing-cut-ready-p after))))))
  :hints (("Goal" :induct (s03-run-uninterrupted-sampler clocks saved)
           :in-theory (disable s03-sampled-numeric-timing-cut-ready-p s03-saved-local-sampler-clock-budget
                               s03-released-isolated-sampler-edge-reduces-the-budget-and-is-ready-while-active
                               s03-live-sampler-edge))
          ("Subgoal *1/1" :use s03-released-isolated-sampler-edge-reduces-the-budget-and-is-ready-while-active)
          ("Subgoal *1/2"
           :use s03-released-isolated-sampler-edge-reduces-the-budget-and-is-ready-while-active
           :cases ((equal clocks 1))
           :expand ((s03-run-uninterrupted-sampler 0 (s03-live-sampler-edge saved)))))
  :rule-classes nil)

(defthm stories260k-fit03-prepared-entry-ends-its-3137-edge-prefix-at-the-terminal-coordinate
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1) (equal (cadr saved) 0))
    (let ((last-pre (s03-run-uninterrupted-sampler 3137 saved)))
      (and (equal (car last-pre) 9) (equal (cadr last-pre) 511)
           (equal (car (s03-run-uninterrupted-sampler 3138 saved)) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge (clocks 3137))
                 (:instance stories260k-fit03-the-actual-isolated-sampler-budget-counts-every-released-active-edge (clocks 3138))
                 (:instance stories260k-fit03-sampler-entry-has-3138-clocks-left (bit-index (nth 17 saved)))
                 (:instance s03-active-timing-countdown-is-positive-and-identifies-the-terminal-crossing
                            (phase (car (s03-run-uninterrupted-sampler 3137 saved)))
                            (row (cadr (s03-run-uninterrupted-sampler 3137 saved)))
                            (index (nth 17 (s03-run-uninterrupted-sampler 3137 saved)))))
           :in-theory (union-theories '(s03-sampled-numeric-timing-cut-ready-p s03-live-sampler-phase-p
                                       s03-saved-local-sampler-clock-budget member-equal
                                       (:e natp) (:e equal) (:e unsigned-byte-p) (:e binary-+) (:e unary--)
                                       (:e <) (:e not))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
