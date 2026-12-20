(in-package "SV")

(include-book "projection-header-validation-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-metadata-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-projection-header-checked-emission-clock (k envs outs)
  (let ((view (fq468-projection-header-validation-ports-fsm-output-map)))
    (and (fq468-clock (fq468-projection-header-validation-ports-fsm-constraints) k envs outs)
         (equal (fq468-frame-buffer-pin view 'reset-seen k outs) 1)
         (equal (fq468-frame-buffer-pin view 'rise-reset-seen (+ 1 k) outs) 1)
         (equal (fq468-frame-buffer-pin view 'after-reset-seen (+ 2 k) outs) 1)
         (equal (fq468-frame-buffer-pin view 'phase-seen k outs) 2)
         (equal (fq468-frame-buffer-pin view 'owner-seen k outs) 1)
         (equal (fq468-frame-buffer-pin view 'clear-seen k outs) 0)
         (equal (fq468-frame-buffer-pin view 'fault-seen k outs) 0)
         (equal (fq468-frame-buffer-pin view 'reader-fault-seen k outs) 0)
         (equal (fq468-frame-buffer-pin view 'upstream-seen k outs) 0)
         (equal (fq468-frame-buffer-pin view 'weight-pop-seen k outs) 0)
         (equal (fq468-frame-buffer-pin view 'emit-seen k outs) 1)
         (equal (fq468-frame-buffer-pin view 'done-seen k outs) 0)
         (unsigned-byte-p 6 (fq468-frame-buffer-pin view 'group-seen k outs))
         (unsigned-byte-p 7 (fq468-frame-buffer-pin view 'lanes-seen k outs))
         (unsigned-byte-p 7 (fq468-frame-buffer-pin view 'count-seen k outs))
         (unsigned-byte-p 13 (fq468-frame-buffer-pin view 'row-seen k outs))
         (unsigned-byte-p 1 (fq468-frame-buffer-pin view 'last-seen k outs))
         (unsigned-byte-p 16 (fq468-frame-buffer-pin view 'multiplier-seen k outs)))))

(defthm fq468-g50-projection-checked-emission-without-fault-uses-the-expected-row
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-header-validation-ports-fsm-output-map))
         (count (fq468-frame-buffer-pin view 'count-seen k outs)))
    (implies (and (fq468-g50-projection-header-checked-emission-clock k envs outs)
                  (equal (fq468-frame-buffer-pin view 'fault-seen (+ 2 k) outs) 0))
             (and (equal (fq468-frame-buffer-pin view 'row-seen k outs)
                         (+ (* 64 (fq468-frame-buffer-pin view 'group-seen k outs)) count))
                  (< count (fq468-frame-buffer-pin view 'lanes-seen k outs))
                  (equal (fq468-frame-buffer-pin view 'count-seen (+ 2 k) outs) (+ 1 count)))))
  :hints (("Goal"
           :use (fq468-g50-header-validation-uses-the-readers-physical-record-pins
                 (:instance fq468-g50-header-validates-the-emitted-row-before-advancing
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-g50-projection-header-checked-emission-clock fq468-outputs
                            fq468-clock fq468-frame-buffer-pin)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take fix
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-header-write-probes-are-the-validated-counter-and-enable
  (let ((validate (fq468-projection-header-validation-ports-fsm-output-map))
        (header (fq468-projection-metadata-header-edge-fsm-output-map)))
    (and (equal (cadr (hons-get 'write-seen header)) (cadr (hons-get 'emit-seen validate)))
         (equal (cadr (hons-get 'write-row-seen header)) (cadr (hons-get 'count-seen validate)))))
  :hints (("Goal" :in-theory (enable fq468-projection-header-validation-ports-fsm-output-map
                                    fq468-projection-metadata-header-edge-fsm-output-map)))
  :rule-classes nil))

(defthm fq468-g50-accepted-metadata-emission-writes-its-addressed-header-row
  (let* ((outs (fq468-outputs envs initst))
         (reader (fq468-projection-metadata-reader-edge-fsm-output-map))
         (validate (fq468-projection-header-validation-ports-fsm-output-map))
         (header (fq468-projection-metadata-header-edge-fsm-output-map))
         (lane (fq468-projection-metadata-emitted-lane reader k outs)))
    (implies (and (fq468-g50-projection-header-checked-emission-clock k envs outs)
                  (equal (fq468-frame-buffer-pin validate 'fault-seen (+ 2 k) outs) 0)
                  (equal (fq468-frame-buffer-pin validate 'group-seen k outs) group)
                  (fq468-projection-metadata-reader-clock group lanes reader owner-map k outs)
                  (fq468-projection-metadata-emits-p reader k outs))
             (fq468-frame-buffer-transfers :write nil lane header k outs)))
  :hints (("Goal"
           :use (fq468-g50-projection-checked-emission-without-fault-uses-the-expected-row
                 fq468-g50-header-validation-uses-the-readers-physical-record-pins
                 fq468-projection-header-write-probes-are-the-validated-counter-and-enable)
           :in-theory (e/d (fq468-g50-projection-header-checked-emission-clock
                            fq468-projection-metadata-reader-clock fq468-projection-metadata-emitted-lane
                            fq468-frame-buffer-transfers fq468-frame-buffer-pin)
                           (fq468-outputs fq468-clock fq468-projection-metadata-record
                            fq468-projection-metadata-emits-p lhs-eval-zx loghead logtail nth
                            fq468-projection-model-response-p))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))
  :rule-classes nil)
