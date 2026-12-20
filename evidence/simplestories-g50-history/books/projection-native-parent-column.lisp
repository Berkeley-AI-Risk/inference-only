(in-package "SV")

(include-book "projection-native-column-transfer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-g50-projection-native-adapter-view ()
  (fq468-projection-rename-probes '((phase . ap-seen))
                                (fq468-projection-column-cursor-ports-fsm-output-map)))

(defund fq468-projection-native-column-release (k outs)
  (let ((map (fq468-projection-column-cursor-ports-fsm-output-map)))
    (and (equal (fq468-projection-tile-pin 'rst-low-seen map k outs) 1)
         (equal (fq468-projection-tile-pin 'rst-rise-seen map (+ 1 k) outs) 1)
         (equal (fq468-projection-tile-pin 'rst-after-seen map (+ 2 k) outs) 1))))

(defund fq468-projection-native-parent-column-clock (k envs outs)
  (let ((map (fq468-projection-column-cursor-ports-fsm-output-map)))
    (and (fq468-projection-native-column-transfer-clock k envs outs)
         (fq468-projection-native-column-release k outs)
         (equal (fq468-projection-tile-pin 'pp-seen map k outs) 3)
         (equal (fq468-projection-tile-pin 'sf-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'ef-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'os-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'load-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'ae-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'we-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 're-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'ge-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'retiring-seen map k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'take-seen map k outs))
         (unsigned-byte-p 10 (fq468-projection-tile-pin 'pc-seen map k outs))
         (unsigned-byte-p 10 (fq468-projection-tile-pin 'pcs-seen map k outs))
         (< (fq468-projection-tile-pin 'pc-seen map k outs)
            (fq468-projection-tile-pin 'pcs-seen map k outs)))))

(defund fq468-projection-native-adapter-column-clock (k envs outs)
  (let ((map (fq468-projection-column-cursor-ports-fsm-output-map)))
    (and (fq468-projection-native-column-transfer-clock k envs outs)
         (fq468-projection-native-column-release k outs)
         (equal (fq468-projection-tile-pin 'cf-seen map k outs) 0)
         (equal (fq468-projection-tile-pin 'hv-seen map k outs) 0)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'last-seen map k outs)))))

(local (defthm fq468-projection-column-sample-indices
  (implies (natp k)
           (and (integerp (+ 1 k)) (<= 1 (+ 1 k)) (equal (+ -1 (+ 1 k)) k)
                (integerp (+ 2 k)) (<= 2 (+ 2 k)) (equal (+ -2 (+ 2 k)) k)))
  :rule-classes nil))

(defthm fq468-g50-parent-cursor-holds-on-stall-and-wraps-on-the-terminal-transfer
  (let* ((outs (fq468-outputs envs initst))
         (parent (fq468-g50-head-ranked-parent-view))
         (column (fq468-projection-parent-column parent k outs))
         (columns (fq468-projection-tile-pin 'columns parent k outs)))
    (implies (fq468-projection-native-parent-column-clock k envs outs)
             (and (equal (fq468-projection-tile-pin 'phase parent (+ 2 k) outs) 3)
                  (equal (fq468-projection-tile-pin 'columns parent (+ 2 k) outs) columns)
                  (equal (fq468-projection-parent-column parent (+ 2 k) outs)
                         (cond ((not (fq468-projection-parent-takes-column parent k outs)) column)
                               ((equal (+ 1 column) columns) 0)
                               (t (+ 1 column)))))))
  :hints (("Goal"
           :use (fq468-projection-column-sample-indices
                 fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
                 (:instance fq468-g50-projection-parent-column-advances-only-on-transfer-and-wraps
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-parent-column-clock fq468-projection-native-column-release
                            fq468-projection-native-column-transfer-clock fq468-projection-parent-column
                            fq468-projection-parent-takes-column fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-column-cursor-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-adapter-cursor-enters-wait-on-the-accepted-stream-marker
  (let* ((outs (fq468-outputs envs initst))
         (parent (fq468-g50-head-ranked-parent-view))
         (adapter (fq468-g50-projection-native-adapter-view))
         (map (fq468-projection-column-cursor-ports-fsm-output-map)))
    (implies (fq468-projection-native-adapter-column-clock k envs outs)
             (equal (fq468-projection-tile-pin 'phase adapter (+ 2 k) outs)
                    (if (and (fq468-projection-parent-takes-column parent k outs)
                             (equal (fq468-projection-tile-pin 'last-seen map k outs) 1)) 3 2))))
  :hints (("Goal"
           :use (fq468-projection-column-sample-indices
                 fq468-g50-projection-ranked-parent-view-uses-the-cursor-ports
                 (:instance fq468-g50-projection-clean-adapter-shares-the-parent-and-engine-weight-transfer
                            (base-cycle k))
                 (:instance fq468-g50-projection-adapter-enters-wait-only-on-terminal-weight-transfer
                            (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))))
           :in-theory (e/d (fq468-projection-native-adapter-column-clock fq468-projection-native-column-release
                            fq468-projection-native-column-transfer-clock fq468-g50-projection-native-adapter-view
                            fq468-projection-parent-takes-column fq468-projection-tile-pin fq468-clock fq468-outputs
                            fq468-projection-column-cursor-ports-fsm-output-map)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx nth nthcdr take
                            svex-envlists-ovtestsimilar lhprobe-constraintlist-overridemux-eval unsigned-byte-p))
           :do-not-induct t))
  :rule-classes nil)
