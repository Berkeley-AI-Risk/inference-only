(in-package "SV")
(include-book "source-pre-head-sampler-idle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s03-before-head-each-core-clock-is-busy-p (pins saved common)
  (if (endp pins) t
    (b* ((cursor (s03-pre-head-saved-cursor saved))
         ((mv next & &) (s03-configured-source-edge saved (car pins) common)))
      (and (s14-progress-domain cursor) (< (nth 2 cursor) 98)
           (s03-before-head-each-core-clock-is-busy-p (cdr pins) next common)))))

(local (defthmd s03-an-active-saved-core-cursor-is-the-numbered-reference-tuple
  (b* ((cursor (s03-pre-head-saved-cursor saved)))
    (implies (s14-progress-domain cursor)
      (and (natp (nth 2 cursor))
           (equal (list 1 0 (nth 2 cursor) (nth 3 cursor) (nth 4 cursor) (nth 5 cursor)
                        (nth 6 cursor) (nth 7 cursor) (nth 8 cursor) (nth 9 cursor))
                  cursor))))
  :hints (("Goal"
           :use ((:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words (prior saved))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor (s03-pre-head-saved-cursor saved)))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (s03-pre-head-saved-cursor saved))))
           :in-theory (union-theories '(s03-cursor-in-reference-field-order s03-cursor-in-launch-field-order
                                        natp unsigned-byte-p integer-range-p nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-pre-head-pc-is-smaller-than-the-score-store-pc
  (implies (and (natp pc) (< pc 98)) (< pc 99))))

(local (defthmd s03-an-active-released-pre-head-clock-frames-the-idle-sampler-from-the-saved-cursor
  (b* ((cursor (s03-pre-head-saved-cursor prior))
       ((mv next & &) (s03-configured-source-edge prior pin common))
       (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (s14-progress-domain cursor) (< (nth 2 cursor) 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0))
      (equal (s03-service-sampler-state next) sampler)))
  :hints (("Goal"
           :use ((:instance s03-an-active-saved-core-cursor-is-the-numbered-reference-tuple (saved prior))
                 (:instance s03-a-pre-head-pc-is-smaller-than-the-score-store-pc (pc (nth 2 (s03-pre-head-saved-cursor prior))))
                 (:instance stories260k-fit03-a-released-pre-head-clock-keeps-the-physical-sampler-idle-and-preserves-its-generator
                            (pins pin) (pc (nth 2 (s03-pre-head-saved-cursor prior)))
                            (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (i (nth 4 (s03-pre-head-saved-cursor prior)))
                            (j (nth 5 (s03-pre-head-saved-cursor prior)))
                            (k (nth 6 (s03-pre-head-saved-cursor prior)))
                            (ell (nth 7 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior)))
                            (limit (nth 9 (s03-pre-head-saved-cursor prior)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-any-released-uncancelled-history-of-active-pre-head-clocks-preserves-the-idle-sampler-and-seed
  (b* ((next (s03-service-state-after-pins pins prior common))
       (sampler (s03-service-sampler-state prior)))
    (implies (and (s03-before-head-each-core-clock-is-busy-p pins prior common)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-typed-sampler-registers-p sampler) (equal (car sampler) 0))
      (equal (s03-service-sampler-state next) sampler)))
  :hints (("Goal" :induct (s03-before-head-each-core-clock-is-busy-p pins prior common)
           :in-theory (union-theories '(s03-before-head-each-core-clock-is-busy-p s03-service-state-after-pins endp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins (car pins)))
                 (:instance s03-an-active-released-pre-head-clock-frames-the-idle-sampler-from-the-saved-cursor
                            (pin (car pins))))))
  :rule-classes nil)
