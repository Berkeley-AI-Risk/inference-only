(in-package "SV")
(include-book "source-final-normalization-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-work-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-normalization-work-clock-saves-the-configured-source-successor
  (equal (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin common)))
         (mv-nth 0 (s03-configured-source-edge prior pin common)))
  :hints (("Goal" :in-theory (enable s03-work-edge s03-configured-source-edge)))))

(defund s03-final-normalization-edge-matches-p (prior pin common tape)
  (b* ((cursor (s03-pre-head-saved-cursor prior))
       (pc (nth 2 cursor))
       (age (nth 3 cursor))
       (lane (nth 4 cursor))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (and (s14-progress-domain cursor)
         (<= 90 pc) (< pc 98)
         (equal (s03-head-contact "rst_n" pre) 1)
         (equal (s03-head-contact "cancel" pre) 0)
         (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
         (implies (and (equal pc 97) (equal age 7))
           (equal (4vec-zero-ext 16 (s03-head-contact "result" pre))
                  (loghead 16 (nth 3 (acl2::s03-reference-final-normalization-retirement
                                      lane (acl2::stories260k-fixed-rom) tape))))))))

(defun s03-final-normalization-prefix-correct-p (pins prior common tape)
  (if (endp pins) t
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (and (s03-final-normalization-edge-matches-p prior (car pins) common tape)
           (s03-final-normalization-prefix-correct-p (cdr pins) next common tape)))))

(local (defthmd s03-a-correct-normalization-edge-preserves-the-completed-prefix-at-its-saved-lane-count
  (let* ((next (mv-nth 0 (s03-configured-source-edge prior pin common)))
         (before (s03-final-normalization-lane-count (s03-pre-head-saved-cursor prior)))
         (after (s03-final-normalization-lane-count (s03-pre-head-saved-cursor next)))
         (normalized (s03-completed-final-normalization tape)))
    (implies (and (s03-final-normalization-edge-matches-p prior pin common tape)
                  (s03-normalization-prefix-matches-p before prior normalized tape)
                  (consp tape))
      (s03-normalization-prefix-matches-p after next normalized tape)))
  :hints (("Goal"
           :use ((:instance s03-a-reached-final-normalization-cursor-is-a-six-bit-lane-with-one-fixed-tape-position
                            (saved prior))
                 (:instance stories260k-fit03-a-correct-final-normalization-clock-advances-the-actual-cursor-and-its-completed-bank
                            (pins pin) (pc (nth 2 (s03-pre-head-saved-cursor prior)))
                            (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (lane (nth 4 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior))))
                 s03-the-normalization-work-clock-saves-the-configured-source-successor)
           :in-theory (union-theories '(s03-final-normalization-edge-matches-p) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-matching-completed-normalization-prefix-is-preserved-through-the-clock-history
  (let* ((end (s03-service-state-after-pins pins prior common))
         (normalized (s03-completed-final-normalization tape)))
    (implies (and (s03-final-normalization-prefix-correct-p pins prior common tape)
                  (s03-normalization-prefix-matches-p (s03-final-normalization-lane-count (s03-pre-head-saved-cursor prior))
                                                       prior normalized tape)
                  (consp tape))
      (s03-normalization-prefix-matches-p (s03-final-normalization-lane-count (s03-pre-head-saved-cursor end))
                                           end normalized tape)))
  :hints (("Goal" :induct (s03-final-normalization-prefix-correct-p pins prior common tape)
           :in-theory (union-theories '(s03-service-state-after-pins s03-final-normalization-prefix-correct-p endp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s03-a-correct-normalization-edge-preserves-the-completed-prefix-at-its-saved-lane-count
                                          (pin (car pins))))))))

(defthm stories260k-fit03-a-correct-final-normalization-prefix-from-pc90-to-pc98-delivers-the-fresh-head-input
  (let ((end (s03-service-state-after-pins pins prior common)))
    (implies (and (equal (nth 2 (s03-pre-head-saved-cursor prior)) 90)
                  (equal (nth 2 (s03-pre-head-saved-cursor end)) 98)
                  (s03-final-normalization-prefix-correct-p pins prior common tape)
                  (consp tape))
      (s03-physical-normalization-matches-reference-p end (s03-completed-final-normalization tape) tape)))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-final-normalization-region-starts-with-an-empty-completed-prefix
                 s03-the-matching-completed-normalization-prefix-is-preserved-through-the-clock-history
                 (:instance stories260k-fit03-the-completed-prefix-on-arrival-at-pc98-provides-the-actual-fresh-head-input
                            (saved (s03-service-state-after-pins pins prior common))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
