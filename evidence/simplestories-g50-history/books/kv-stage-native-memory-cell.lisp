(in-package "SV")

(include-book "kv-stage-memory-lanes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "q-operand-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "projection-tile-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun fq468-kv-stage-lane-cases (lane count suffix)
  (if (zp count)
      nil
    (cons (list lane (list (fq468-kv-stage-lane-name "FQ468-G50-KV-STAGE-LANE-" lane suffix)))
          (fq468-kv-stage-lane-cases (+ 1 lane) (1- count) suffix))))

(make-event
 `(defund fq468-kv-stage-native-lane-map (lane)
    (case lane ,@(fq468-kv-stage-lane-cases 0 16 "-PORTS-FSM-OUTPUT-MAP"))))

(make-event
 `(defund fq468-kv-stage-native-lane-constraints (lane)
    (case lane ,@(fq468-kv-stage-lane-cases 0 16 "-PORTS-FSM-CONSTRAINTS"))))

(defund fq468-kv-stage-native-lane-cell (lane address k outs)
  (4vec-part-select (* 32 (- 7 address)) 32
                    (fq468-projection-tile-pin 'memory-seen (fq468-kv-stage-native-lane-map lane) k outs)))

(defund fq468-kv-stage-native-lane-write-clock (lane k envs outs)
  (let* ((map (fq468-kv-stage-native-lane-map lane))
         (write (fq468-projection-tile-pin 'write-seen map k outs))
         (coordinate (fq468-projection-tile-pin 'coordinate-seen map k outs))
         (memory (fq468-projection-tile-pin 'memory-seen map k outs))
         (rise (+ 1 k)))
    (and (fq468-clock (fq468-kv-stage-native-lane-constraints lane) k envs outs)
         (unsigned-byte-p 1 write)
         (unsigned-byte-p 7 coordinate)
         (equal (fq468-projection-tile-pin 'rise-write-seen map rise outs) write)
         (equal (fq468-projection-tile-pin 'rise-coordinate-seen map rise outs) coordinate)
         (unsigned-byte-p 256 (4vec->upper memory))
         (unsigned-byte-p 256 (4vec->lower memory))
         (implies (equal write 1)
                  (let ((key (fq468-projection-tile-pin 'key-seen map k outs))
                        (value (fq468-projection-tile-pin 'value-seen map k outs)))
                    (and (unsigned-byte-p 16 key)
                         (unsigned-byte-p 16 value)
                         (equal (fq468-projection-tile-pin 'rise-key-seen map rise outs) key)
                         (equal (fq468-projection-tile-pin 'rise-value-seen map rise outs) value)))))))

(defund fq468-kv-stage-native-lane-hit (lane address k outs)
  (let* ((map (fq468-kv-stage-native-lane-map lane))
         (coordinate (fq468-projection-tile-pin 'coordinate-seen map k outs)))
    (and (equal (fq468-projection-tile-pin 'write-seen map k outs) 1)
         (equal (loghead 4 coordinate) lane)
         (equal (logtail 4 coordinate) address))))

(defund fq468-kv-stage-native-lane-cell-known (lane address k outs)
  (or (fq468-kv-stage-native-lane-hit lane address k outs)
      (integerp (fq468-kv-stage-native-lane-cell lane address k outs))))

(defund fq468-kv-stage-native-lane-next-cell (lane address k outs)
  (let ((map (fq468-kv-stage-native-lane-map lane)))
    (if (fq468-kv-stage-native-lane-hit lane address k outs)
        (logapp 16 (fq468-projection-tile-pin 'key-seen map k outs)
                   (fq468-projection-tile-pin 'value-seen map k outs))
      (fq468-kv-stage-native-lane-cell lane address k outs))))

(local (defthm fq468-kv-stage-lane-memory-rails-reconstruct-the-probe
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-define-kv-stage-sampled-lane (lane)
  (let* ((p "FQ468-G50-KV-STAGE-LANE-")
         (map (fq468-kv-stage-lane-name p lane "-PORTS-FSM-OUTPUT-MAP"))
         (before '(fq468-outputs envs initst))
         (mem `(fq468-projection-tile-pin 'memory-seen (,map) k ,before)))
    `(local
       (defthm ,(fq468-kv-stage-lane-name p lane "-SAMPLED-CELL-UPDATE")
         (let ((outs (fq468-outputs envs initst)))
           (implies (and (unsigned-byte-p 3 address)
                         (fq468-kv-stage-native-lane-write-clock ,lane k envs outs)
                         (fq468-kv-stage-native-lane-cell-known ,lane address k outs))
                    (equal (fq468-kv-stage-native-lane-cell ,lane address (+ 2 k) outs)
                           (fq468-kv-stage-native-lane-next-cell ,lane address k outs))))
         :hints (("Goal"
                  :use ((:instance ,(fq468-kv-stage-lane-name p lane "-WRITES-ITS-SELECTED-CELL")
                           (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k)))
                        (:instance ,(fq468-kv-stage-lane-name p lane "-RETAINS-AN-UNTOUCHED-CELL")
                           (base-cycle k) (base-cycle+1 (+ 1 k)) (base-cycle+2 (+ 2 k))
                           (hi (4vec->upper ,mem)) (lo (4vec->lower ,mem))))
                  :in-theory (e/d (fq468-kv-stage-native-lane-write-clock fq468-kv-stage-native-lane-cell
                                   fq468-kv-stage-native-lane-map fq468-kv-stage-native-lane-constraints
                                   fq468-kv-stage-native-lane-hit fq468-kv-stage-native-lane-cell-known
                                   fq468-kv-stage-native-lane-next-cell
                                   fq468-projection-tile-pin fq468-outputs fq468-clock ,map)
                                  (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                                   nth nthcdr take unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower
                                   loghead logtail logapp 4vec-fix-is-4vec-of-fields
                                   lhprobe-constraintlist-overridemux-eval svex-envlists-ovtestsimilar
                                   (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
                  :do-not-induct t))
         :rule-classes nil))))

(local (defun fq468-kv-stage-sampled-lane-hint (clause)
  (if (endp clause)
      nil
    (let* ((literal (car clause))
           (call (and (consp literal) (eq (car literal) 'not) (cadr literal)))
           (lane (and (consp call)
                      (eq (car call) 'fq468-kv-stage-native-lane-write-clock)
                      (consp (cadr call)) (eq (caadr call) 'quote)
                      (cadadr call))))
      (if (and (natp lane) (< lane 16))
          (list :use (fq468-kv-stage-lane-name "FQ468-G50-KV-STAGE-LANE-" lane "-SAMPLED-CELL-UPDATE"))
        (fq468-kv-stage-sampled-lane-hint (cdr clause)))))))

(encapsulate nil
 (fq468-define-kv-stage-sampled-lane 0)
 (fq468-define-kv-stage-sampled-lane 1)
 (fq468-define-kv-stage-sampled-lane 2)
 (fq468-define-kv-stage-sampled-lane 3)
 (fq468-define-kv-stage-sampled-lane 4)
 (fq468-define-kv-stage-sampled-lane 5)
 (fq468-define-kv-stage-sampled-lane 6)
 (fq468-define-kv-stage-sampled-lane 7)
 (fq468-define-kv-stage-sampled-lane 8)
 (fq468-define-kv-stage-sampled-lane 9)
 (fq468-define-kv-stage-sampled-lane 10)
 (fq468-define-kv-stage-sampled-lane 11)
 (fq468-define-kv-stage-sampled-lane 12)
 (fq468-define-kv-stage-sampled-lane 13)
 (fq468-define-kv-stage-sampled-lane 14)
 (fq468-define-kv-stage-sampled-lane 15)

 (defthm fq468-g50-kv-stage-sampled-lane-updates-its-watched-cell
   (let ((outs (fq468-outputs envs initst)))
     (implies (and (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
                   (unsigned-byte-p 3 address)
                   (fq468-kv-stage-native-lane-write-clock lane k envs outs)
                   (fq468-kv-stage-native-lane-cell-known lane address k outs))
              (equal (fq468-kv-stage-native-lane-cell lane address (+ 2 k) outs)
                     (fq468-kv-stage-native-lane-next-cell lane address k outs))))
   :hints (("Goal"
            :in-theory (disable fq468-outputs fq468-kv-stage-native-lane-map
                                fq468-kv-stage-native-lane-write-clock fq468-kv-stage-native-lane-cell
                                fq468-kv-stage-native-lane-hit fq468-kv-stage-native-lane-cell-known
                                fq468-kv-stage-native-lane-next-cell
                                fq468-projection-tile-pin loghead logtail logapp)
            :do-not-induct t)
           (and stable-under-simplificationp (fq468-kv-stage-sampled-lane-hint clause)))
   :rule-classes nil))
