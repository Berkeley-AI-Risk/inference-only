(in-package "SV")

(include-book "kv-stage-memory-read-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-memory-cell" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(make-event
 `(defund fq468-kv-stage-native-lane-read-map (lane)
    (case lane ,@(fq468-kv-stage-lane-cases 0 16 "-READ-PORTS-FSM-OUTPUT-MAP"))))

(make-event
 `(defund fq468-kv-stage-native-lane-read-constraints (lane)
    (case lane ,@(fq468-kv-stage-lane-cases 0 16 "-READ-PORTS-FSM-CONSTRAINTS"))))

(defund fq468-kv-stage-native-lane-read-address (lane k outs)
  (fq468-projection-tile-pin 'address-seen (fq468-kv-stage-native-lane-read-map lane) k outs))

(defund fq468-kv-stage-native-lane-read-data (lane k outs)
  (fq468-projection-tile-pin 'pair (fq468-kv-stage-native-lane-read-map lane) k outs))

(defund fq468-kv-stage-native-lane-read-clock (lane k envs outs)
  (let ((map (fq468-kv-stage-native-lane-read-map lane)))
    (and (natp k)
         (<= (+ k 1) (len envs))
         (lhprobe-constraintlist-overridemux-eval
          (fq468-kv-stage-native-lane-read-constraints lane) (nthcdr k envs) (nthcdr k outs))
         (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
         (unsigned-byte-p 3 (fq468-kv-stage-native-lane-read-address lane k outs))
         (unsigned-byte-p 256 (4vec->upper (fq468-projection-tile-pin 'memory-seen map k outs)))
         (unsigned-byte-p 256 (4vec->lower (fq468-projection-tile-pin 'memory-seen map k outs))))))

(local (defthm fq468-kv-stage-read-memory-rails-reconstruct-the-probe
  (equal (4vec (4vec->upper (lhs-eval-zx lhs env)) (4vec->lower (lhs-eval-zx lhs env)))
         (lhs-eval-zx lhs env))
  :hints (("Goal" :use ((:instance 4vec-fix-is-4vec-of-fields (x (lhs-eval-zx lhs env))))
           :in-theory (disable 4vec-fix-is-4vec-of-fields)))))

(defmacro fq468-define-kv-stage-sampled-read (lane)
  (let* ((p "FQ468-G50-KV-STAGE-LANE-")
         (read-map (fq468-kv-stage-lane-name p lane "-READ-PORTS-FSM-OUTPUT-MAP"))
         (mem-map (fq468-kv-stage-lane-name p lane "-PORTS-FSM-OUTPUT-MAP"))
         (mem `(fq468-projection-tile-pin 'memory-seen (,read-map) k (fq468-outputs envs initst))))
    `(local
       (defthm ,(fq468-kv-stage-lane-name p lane "-SAMPLED-READ")
         (let* ((outs (fq468-outputs envs initst))
                (cell (fq468-kv-stage-native-lane-cell
                       ,lane (fq468-kv-stage-native-lane-read-address ,lane k outs) k outs)))
           (implies (and (fq468-kv-stage-native-lane-read-clock ,lane k envs outs) (integerp cell))
                    (equal (fq468-kv-stage-native-lane-read-data ,lane k outs) cell)))
         :hints (("Goal"
                  :use ((:instance ,(fq468-kv-stage-lane-name p lane "-READS-ITS-ADDRESSED-CELL")
                           (base-cycle k) (hi (4vec->upper ,mem)) (lo (4vec->lower ,mem))))
                  :in-theory
                  (e/d (fq468-kv-stage-native-lane-read-clock fq468-kv-stage-native-lane-read-address
                        fq468-kv-stage-native-lane-read-map fq468-kv-stage-native-lane-read-data
                        fq468-kv-stage-native-lane-read-constraints fq468-kv-stage-native-lane-cell
                        fq468-kv-stage-native-lane-map fq468-projection-tile-pin fq468-outputs
                        ,read-map ,mem-map)
                       (fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                        nth nthcdr take unsigned-byte-p 4vec-part-select 4vec 4vec->upper 4vec->lower
                        4vec-fix-is-4vec-of-fields lhprobe-constraintlist-overridemux-eval
                        svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
                  :do-not-induct t))
         :rule-classes nil))))

(local (defun fq468-kv-stage-sampled-read-hint (clause)
  (if (endp clause)
      nil
    (let* ((literal (car clause))
           (call (and (consp literal) (eq (car literal) 'not) (cadr literal)))
           (lane (and (consp call) (eq (car call) 'fq468-kv-stage-native-lane-read-clock)
                      (consp (cadr call)) (eq (caadr call) 'quote) (cadadr call))))
      (if (and (natp lane) (< lane 16))
          (list :use (fq468-kv-stage-lane-name "FQ468-G50-KV-STAGE-LANE-" lane "-SAMPLED-READ"))
        (fq468-kv-stage-sampled-read-hint (cdr clause)))))))

(encapsulate nil
 (fq468-define-kv-stage-sampled-read 0)
 (fq468-define-kv-stage-sampled-read 1)
 (fq468-define-kv-stage-sampled-read 2)
 (fq468-define-kv-stage-sampled-read 3)
 (fq468-define-kv-stage-sampled-read 4)
 (fq468-define-kv-stage-sampled-read 5)
 (fq468-define-kv-stage-sampled-read 6)
 (fq468-define-kv-stage-sampled-read 7)
 (fq468-define-kv-stage-sampled-read 8)
 (fq468-define-kv-stage-sampled-read 9)
 (fq468-define-kv-stage-sampled-read 10)
 (fq468-define-kv-stage-sampled-read 11)
 (fq468-define-kv-stage-sampled-read 12)
 (fq468-define-kv-stage-sampled-read 13)
 (fq468-define-kv-stage-sampled-read 14)
 (fq468-define-kv-stage-sampled-read 15)

 (defthm fq468-g50-kv-stage-read-port-returns-the-sampled-lane-cell
   (let* ((outs (fq468-outputs envs initst))
          (cell (fq468-kv-stage-native-lane-cell
                 lane (fq468-kv-stage-native-lane-read-address lane k outs) k outs)))
     (implies (and (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
                   (fq468-kv-stage-native-lane-read-clock lane k envs outs)
                   (integerp cell))
              (equal (fq468-kv-stage-native-lane-read-data lane k outs) cell)))
   :hints (("Goal" :in-theory (disable fq468-outputs fq468-kv-stage-native-lane-read-clock
                                      fq468-kv-stage-native-lane-cell fq468-kv-stage-native-lane-read-address
                                      fq468-kv-stage-native-lane-read-data)
            :do-not-induct t)
           (and stable-under-simplificationp (fq468-kv-stage-sampled-read-hint clause)))
   :rule-classes nil))
