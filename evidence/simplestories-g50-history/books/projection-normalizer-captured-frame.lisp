(in-package "SV")

(include-book "projection-normalizer-capture-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-normalizer-record-ram-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-native-normalizer-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/fgl/bitops" :dir :system))
(defattach fgl::fgl-satlink-config hc-checked-solver)
(value-triple (acl2::tshell-ensure))

(defund fq468-projection-capture-gate-pin (key k outs)
  (fq468-projection-tile-pin key (fq468-projection-normalizer-capture-gate-fsm-output-map) k outs))

(local (defthm fq468-projection-ram-and-capture-gate-observe-the-native-normalizer-pins
  (let ((view (fq468-projection-native-normalizer-view)))
    (and (equal (fq468-projection-capture-gate-pin 'valid-seen k outs)
                (fq468-projection-tile-pin 'input-valid view k outs))
         (equal (fq468-projection-capture-gate-pin 'ready-seen k outs)
                (fq468-projection-tile-pin 'input-ready view k outs))
         (equal (fq468-projection-capture-gate-pin 'last-seen k outs)
                (fq468-projection-tile-pin 'input-last view k outs))
         (equal (fq468-projection-capture-gate-pin 'row-seen k outs)
                (fq468-projection-tile-pin 'input-row view k outs))
         (equal (fq468-projection-record-ram-pin 'row-seen k outs)
                (fq468-projection-tile-pin 'input-row view k outs))
         (equal (fq468-projection-record-ram-pin 'raw-seen k outs)
                (fq468-projection-tile-pin 'input-raw view k outs))
         (equal (fq468-projection-record-ram-pin 'exp-seen k outs)
                (fq468-projection-tile-pin 'input-exponent view k outs))
         (equal (fq468-projection-capture-gate-pin 'write-enable k outs)
                (fq468-projection-record-ram-pin 'write-seen k outs))))
  :hints (("Goal"
           :in-theory (enable fq468-projection-capture-gate-pin fq468-projection-tile-pin
                              fq468-projection-normalizer-capture-gate-fsm-output-map
                              fq468-projection-record-ram-pin fq468-frame-buffer-pin
                              fq468-projection-normalizer-record-ram-fsm-output-map
                              fq468-projection-native-normalizer-view
                              fq468-projection-sink-ports-fsm-output-map
                              fq468-projection-rename-probes)))))

; A legal accepted input must name the current slot and assert LAST exactly
; at the registered frame bound. On a quiet clock neither payload is needed.
(defund fq468-projection-ordered-capture-clock (k envs outs)
  (let* ((view (fq468-projection-native-normalizer-view))
         (row (fq468-projection-tile-pin 'input-row view k outs))
         (last-row (fq468-projection-tile-pin 'input-last view k outs))
         (rows (fq468-projection-capture-gate-pin 'rows-seen k outs))
         (cursor (fq468-projection-capture-gate-pin 'cursor-seen k outs)))
    (and (fq468-clock (fq468-projection-normalizer-capture-gate-fsm-constraints) k envs outs)
         (fq468-clock (fq468-projection-normalizer-record-ram-fsm-constraints) k envs outs)
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'input-valid view k outs))
         (unsigned-byte-p 1 (fq468-projection-tile-pin 'input-ready view k outs))
         (unsigned-byte-p 10 row) (unsigned-byte-p 1 last-row)
         (unsigned-byte-p 10 rows) (unsigned-byte-p 10 cursor)
         (implies (fq468-projection-normalizer-takes-row view k outs)
                  (and (< row 682) (equal row cursor)
                       (equal last-row (if (equal cursor (loghead 10 (1- rows))) 1 0))
                       (unsigned-byte-p 50 (fq468-projection-tile-pin 'input-raw view k outs))
                       (unsigned-byte-p 8 (fq468-projection-tile-pin 'input-exponent view k outs)))))))

(local (defthm fq468-projection-capture-low-sample-has-no-overrides
  (implies (svex-envlists-ovtestsimilar (take 3 (nthcdr k envs)) '(nil nil nil))
           (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil)))
  :hints (("Goal" :in-theory (enable svex-envlists-ovtestsimilar take)))))

(local (defthm fq468-projection-ordered-capture-enables-one-physical-write
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-native-normalizer-view))
         (accepted (fq468-projection-normalizer-takes-row view k outs)))
    (implies (fq468-projection-ordered-capture-clock k envs outs)
             (and (equal (fq468-projection-record-ram-pin 'write-seen k outs)
                         (if accepted 1 0))
                  (fq468-projection-record-clock k envs outs))))
  :hints (("Goal"
           :use (fq468-projection-capture-low-sample-has-no-overrides
                 (:instance fq468-g50-projection-normalizer-write-enable-checks-the-accepted-row-and-last
                    (base-cycle k)))
           :in-theory (e/d (fq468-projection-ordered-capture-clock fq468-projection-capture-gate-pin
                            fq468-projection-tile-pin fq468-projection-record-ram-pin fq468-frame-buffer-pin
                            fq468-projection-record-clock fq468-clock fq468-outputs
                            fq468-projection-normalizer-takes-row)
                           (fq468-projection-normalizer-capture-gate-fsm-output-map
                            fq468-projection-normalizer-record-ram-fsm-output-map
                            fq468-projection-native-normalizer-view
                            lhs-eval-zx fsm-eval g50-candidate-board-fsm unsigned-byte-p
                            nth nthcdr take lhs-eval-zx-of-cons svex-envlists-ovtestsimilar
                            lhprobe-constraintlist-overridemux-eval
                            fq468-projection-capture-low-sample-has-no-overrides
                            nthcdr-of-fsm-eval-is-fsm-eval acl2::take-of-1
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil))

(defund fq468-projection-packed-input-record (record)
  (logapp 50 (cadr record) (loghead 8 (caddr record))))

(local (fgl::def-fgl-thm fq468-projection-signed-record-repacks-the-physical-bits
  :hyp (and (unsigned-byte-p 50 raw) (unsigned-byte-p 8 exp))
  :concl (equal (logapp 50 (logext 50 raw) (loghead 8 (logext 8 exp)))
                (logapp 50 raw exp))))

(defthm fq468-g50-projection-an-ordered-input-captures-the-record-in-its-physical-slot
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-native-normalizer-view))
         (accepted (and (fq468-projection-normalizer-takes-row view k outs)
                        (equal (fq468-projection-tile-pin 'input-row view k outs) slot)))
         (prior (fq468-projection-record-slot slot k outs)))
    (implies (and (fq468-projection-ordered-capture-clock k envs outs)
                  (unsigned-byte-p 10 slot) (< slot 682)
                  (or accepted (integerp prior)))
             (equal (fq468-projection-record-slot slot (+ 2 k) outs)
                    (if accepted
                        (fq468-projection-packed-input-record
                         (fq468-projection-normalizer-job-row view k outs))
                      prior))))
  :hints (("Goal"
           :use (fq468-projection-ordered-capture-enables-one-physical-write
                 fq468-g50-projection-record-clock-writes-or-holds-the-watched-slot)
           :in-theory (e/d (fq468-projection-ordered-capture-clock fq468-projection-packed-input-record
                            fq468-projection-normalizer-job-row fq468-projection-record-write-to-slot
                            fq468-projection-record-write-word)
                           (fq468-outputs fq468-projection-record-clock fq468-projection-record-slot
                            fq468-projection-normalizer-takes-row fq468-projection-native-normalizer-view
                            fq468-projection-tile-pin fq468-projection-record-ram-pin
                            fq468-projection-capture-gate-pin unsigned-byte-p logapp logext loghead))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-ordered-capture-window (n k envs outs)
  (if (zp n)
      t
    (and (fq468-projection-ordered-capture-window (1- n) k envs outs)
         (fq468-projection-ordered-capture-clock (+ k (* 2 (1- n))) envs outs))))

; The latest accepted record for this slot, or nil before its first write.
(defun fq468-projection-latest-input-word (records slot)
  (if (endp records)
      nil
    (or (fq468-projection-latest-input-word (cdr records) slot)
        (and (equal (caar records) slot)
             (fq468-projection-packed-input-record (car records))))))

(local (defthm fq468-projection-latest-input-word-of-single-record-append
  (equal (fq468-projection-latest-input-word (append records (list record)) slot)
         (if (equal (car record) slot)
             (fq468-projection-packed-input-record record)
           (fq468-projection-latest-input-word records slot)))
  :hints (("Goal" :induct (fq468-projection-latest-input-word records slot)
           :in-theory (disable fq468-projection-packed-input-record)))))

(defthm fq468-g50-projection-physical-ram-holds-the-latest-accepted-input-word
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-projection-native-normalizer-view))
         (records (fq468-projection-normalizer-job-rows n k view outs))
         (word (fq468-projection-latest-input-word records slot)))
    (implies (and (natp n) (natp k) (unsigned-byte-p 10 slot) (< slot 682)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (integerp word))
             (equal (fq468-projection-record-slot slot (+ k (* 2 n)) outs) word)))
  :hints (("Goal"
           :induct (fq468-projection-ordered-capture-window n k envs (fq468-outputs envs initst))
           :in-theory (disable fq468-outputs fq468-projection-normalizer-takes-row
                               fq468-projection-normalizer-job-row fq468-projection-record-slot
                               fq468-projection-ordered-capture-clock fq468-projection-native-normalizer-view
                               fq468-projection-latest-input-word fq468-projection-packed-input-record)
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1"
           :expand ((fq468-projection-latest-input-word nil slot)))
          ("Subgoal *1/2"
           :use ((:instance fq468-g50-projection-an-ordered-input-captures-the-record-in-its-physical-slot
                    (k (+ k (* 2 (1- n))))))
           :in-theory (e/d (fq468-projection-normalizer-job-rows fq468-projection-normalizer-job-row)
                           (fq468-outputs fq468-projection-normalizer-takes-row
                            fq468-projection-record-slot fq468-projection-tile-pin
                            fq468-projection-ordered-capture-clock fq468-projection-native-normalizer-view
                            fq468-projection-latest-input-word fq468-projection-packed-input-record))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-projection-normalizer-captures-the-fixed-qkv-model-frame-in-physical-ram
  (let* ((outs (fq468-outputs envs initst))
         (groups (fq468-qkv-native-frame-groups schedule layer job 0 image))
         (total (if (equal job 0) 256 128))
         (n (fq468-projection-frame-clocks groups))
         (word (fq468-projection-latest-input-word
                (fq468-projection-frame-model-rows groups 0 total xs input-exp) slot)))
    (implies (and (natp k) (natp n) (unsigned-byte-p 10 slot) (< slot 682)
                  (member-equal job '(0 1 2))
                  (equal (len schedule) (fq468-fixed-projection-groups job))
                  (fq468-projection-native-frame-window groups k 0 total xs input-exp envs outs)
                  (fq468-projection-ordered-capture-window n k envs outs)
                  (integerp word))
             (equal (fq468-projection-record-slot slot (+ k (* 2 n)) outs) word)))
  :hints (("Goal"
           :use (fq468-g50-native-normalizer-assembles-the-fixed-qkv-frame
                 (:instance fq468-g50-projection-physical-ram-holds-the-latest-accepted-input-word
                   (n (fq468-projection-frame-clocks
                       (fq468-qkv-native-frame-groups schedule layer job 0 image)))))
           :in-theory (disable fq468-outputs fq468-projection-frame-clocks fq468-qkv-native-frame-groups
                               fq468-projection-native-frame-window fq468-projection-ordered-capture-window
                               fq468-projection-frame-model-rows fq468-projection-normalizer-job-rows
                               fq468-projection-native-normalizer-view fq468-projection-latest-input-word
                               fq468-projection-record-slot)
           :do-not-induct t))
  :rule-classes nil)
