(in-package "SV")

(include-book "kv-stage-paired-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-paired-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defun fq468-kv-stage-remap-probes (names probes)
  (if (endp names)
      nil
    (cons (cons (caar names) (cdr (hons-get (cdar names) probes)))
          (fq468-kv-stage-remap-probes (cdr names) probes))))

(defund fq468-kv-stage-native-datapath-view ()
  (fq468-kv-stage-remap-probes
   '((phase . phase-seen) (stage . stage-seen) (service-started . started-seen)
     (input-index . row-seen) (pair-pending . pending-seen) (input-done . done-seen))
   (fq468-kv-stage-paired-ports-fsm-output-map)))

(defund fq468-kv-stage-native-writer-view ()
  (fq468-kv-stage-remap-probes
   '((payload-valid . pair-valid) (payload-ready . pr-seen) (coordinate . pair-row)
     (key . pair-key) (value . pair-value) (last . pair-last)
     (begin-valid . begin-valid) (begin-ready . br-seen) (layer . stage-layer) (position . stage-position)
     (key-exponents . stage-key-exp) (value-exponents . stage-value-exp))
   (fq468-kv-stage-paired-ports-fsm-output-map)))

(defund fq468-kv-stage-native-key-view ()
  (fq468-kv-stage-remap-probes
   '((read . key-read) (read-row . key-row) (read-word . kw-seen) (stored-exponent . ke-seen))
   (fq468-kv-stage-paired-ports-fsm-output-map)))

(defund fq468-kv-stage-native-value-view ()
  (fq468-kv-stage-remap-probes
   '((read . value-read) (read-row . value-row) (read-word . vw-seen) (stored-exponent . ve-seen))
   (fq468-kv-stage-paired-ports-fsm-output-map)))

(defund fq468-kv-native-stage-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-stage-paired-ports-fsm-output-map) k outs))

; Read direct data slices from the compiled FSM. The control edge uses
; temporary overrides on registers, which do not follow aliased output wires.
(local (defthm fq468-kv-native-payload-and-descriptor-are-direct-physical-ports
  (and (equal (fq468-kv-native-stage-pin 'pair-key k outs) (fq468-kv-native-stage-pin 'kw-seen k outs))
       (equal (fq468-kv-native-stage-pin 'pair-value k outs) (fq468-kv-native-stage-pin 'vw-seen k outs))
       (equal (fq468-kv-native-stage-pin 'pair-row k outs)
              (4vec-part-select 0 7 (fq468-kv-native-stage-pin 'row-seen k outs)))
       (equal (fq468-kv-native-stage-pin 'stage-layer k outs) (fq468-kv-native-stage-pin 'layer-seen k outs))
       (equal (fq468-kv-native-stage-pin 'stage-key-exp k outs)
              (4vec-concat 8 (fq468-kv-native-stage-pin 'ke-seen k outs) (fq468-kv-native-stage-pin 'ke-seen k outs)))
       (equal (fq468-kv-native-stage-pin 'stage-value-exp k outs)
              (4vec-concat 8 (fq468-kv-native-stage-pin 've-seen k outs) (fq468-kv-native-stage-pin 've-seen k outs))))
  :hints (("Goal"
           :in-theory (e/d (fq468-kv-native-stage-pin fq468-projection-tile-pin
                            fq468-kv-stage-paired-ports-fsm-output-map lhs-eval-zx-of-cons lhs-eval-zx-of-nil
                            4vec-part-select 4vec-concat 4vec-zero-ext bitops::loghead-of-loghead-split)
                           (lhs-eval-zx nth loghead))))
  :rule-classes nil))

(defund fq468-kv-native-released-clock (k envs outs)
  (and (fq468-clock (fq468-kv-stage-paired-ports-fsm-constraints) k envs outs)
       (equal (fq468-kv-native-stage-pin 'rst-low-seen k outs) 1)
       (equal (fq468-kv-native-stage-pin 'rst-rise-seen (+ 1 k) outs) 1)
       (equal (fq468-kv-native-stage-pin 'rst-after-seen (+ 2 k) outs) 1)
       (equal (fq468-kv-native-stage-pin 'phase-seen k outs) 4)
       (equal (fq468-kv-native-stage-pin 'stage-seen k outs) 6)
       (equal (fq468-kv-native-stage-pin 'clear-seen k outs) 0)
       (equal (fq468-kv-native-stage-pin 'fault-seen k outs) 0)
       (unsigned-byte-p 1 (fq468-kv-native-stage-pin 'br-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-native-stage-pin 'pr-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-native-stage-pin 'pending-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-native-stage-pin 'done-seen k outs))
       (unsigned-byte-p 7 (fq468-kv-native-stage-pin 'row-seen k outs))))

(local (defthm fq468-kv-seven-bit-index-keeps-the-entire-coordinate
  (implies (unsigned-byte-p 7 row)
           (equal (4vec-part-select 0 7 row) row))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-p-when-integerp 4vec->upper 4vec->lower
                            acl2::loghead-identity)
                           (loghead))))
  :rule-classes nil))

(defthm fq468-g50-live-kv-stage-clock-derives-the-paired-cache-contacts
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (fq468-kv-native-released-clock k envs outs)
                  (equal (fq468-kv-native-stage-pin 'started-seen k outs) 1))
             (fq468-kv-stage-clock-contacts
              (fq468-kv-stage-native-datapath-view) (fq468-kv-stage-native-writer-view)
              (fq468-kv-stage-native-key-view) (fq468-kv-stage-native-value-view) k outs)))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-stage-routes-one-descriptor-and-one-pending-pair
                   (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                 (:instance fq468-kv-native-payload-and-descriptor-are-direct-physical-ports
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-kv-seven-bit-index-keeps-the-entire-coordinate
                   (row (fq468-kv-native-stage-pin 'row-seen k (fq468-outputs envs initst)))))
           :in-theory (e/d (fq468-kv-native-released-clock fq468-kv-stage-clock-contacts fq468-kv-stage-takes-pair
                            fq468-kv-stage-native-datapath-view fq468-kv-stage-native-writer-view
                            fq468-kv-stage-native-key-view fq468-kv-stage-native-value-view
                            fq468-kv-native-stage-pin fq468-projection-tile-pin fq468-kv-stage-paired-ports-fsm-output-map
                            fq468-outputs fq468-clock unsigned-byte-p integer-range-p)
                           (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons nth nthcdr take loghead
                            4vec-part-select 4vec-zero-ext 4vec-equal
                            lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                            (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)
