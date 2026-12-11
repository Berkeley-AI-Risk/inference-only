(in-package "SV")
(include-book "source-layer-normalization-output-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-data-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-a-released-layer-rms-clock-before-retirement-preserves-the-normalized-word
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
    (implies (and (member-equal pc '(6 7 8 9 63 64 65 66))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< age 7) (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-physical-final-normalization-word probe next)
             (s03-physical-final-normalization-word probe prior))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 ell pos limit)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins) (i lane) (j 0) (k 0))
                 (:instance stories260k-fit03-a-layer-rms-clock-writes-only-the-selected-normalized-word-on-saturation-retirement
                            (retire 0)))
           :in-theory (union-theories '(member-equal len true-listp nth car-cons cdr-cons
                                        (:e unsigned-byte-p) (:e bitp) (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defun s03-follow-the-released-fast-layer-rms-prefix (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-released-fast-layer-rms-prefix (cdr pins) next common (1+ age))))))

(local (defthm s03-a-positive-layer-rms-prefix-takes-its-first-clock-before-retirement
  (implies (and (consp pins) (natp age) (<= (+ age (len pins)) 7))
    (and (< age 7) (natp (1+ age)) (<= (+ (1+ age) (len (cdr pins))) 7)))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthm stories260k-fit03-a-released-fast-layer-rms-prefix-frames-denominator-activation-and-normalized-words
  (b* ((cursor (list 1 0 pc age lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(6 7 9 63 64 66))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (not (member-equal (car (s14-progress-decode pc pos)) '(2 9 11)))
                  (natp age) (<= (+ age (len pins)) 7)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 48 den)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-physical-final-normalization-word probe next)
                  (s03-physical-final-normalization-word probe prior)))))
  :hints (("Goal"
           :induct (s03-follow-the-released-fast-layer-rms-prefix pins prior common age)
           :in-theory (union-theories '(endp (:induction s03-follow-the-released-fast-layer-rms-prefix))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-positive-layer-rms-prefix-takes-its-first-clock-before-retirement
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-before-fast-retirement-the-source-clock-keeps-the-instruction-and-determines-its-issue-bit
                            (pin (car pins)) (i lane) (j 0) (k 0))
                 (:instance stories260k-fit03-the-released-layer-gain-division-and-saturation-clocks-preserve-the-saved-denominator-and-activation-bank
                            (pin (car pins)))
                 (:instance s03-a-released-layer-rms-clock-before-retirement-preserves-the-normalized-word
                            (pins (car pins))))
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp member-equal (:e equal)) (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common))
           :in-theory (union-theories '(endp) (theory 'minimal-theory))))
  :rule-classes nil)
