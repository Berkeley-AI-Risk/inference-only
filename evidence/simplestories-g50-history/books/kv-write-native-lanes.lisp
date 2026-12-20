(in-package "SV")

(include-book "kv-write-native-mux" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-stage-native-memory-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (defun fq468-kv-write-lane-read-map-theory (cases)
  (if (endp cases)
      nil
    (cons (caadar cases) (fq468-kv-write-lane-read-map-theory (cdr cases))))))

(local (make-event
  `(defthm fq468-kv-write-pair-probes-are-the-physical-lane-read-ports
     (implies (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
              (and (equal (fq468-kv-write-native-pair lane k outs)
                          (fq468-kv-stage-native-lane-read-data lane k outs))
                   (equal (fq468-kv-write-native-pin 'address k outs)
                          (fq468-kv-stage-native-lane-read-address lane k outs))))
     :hints (("Goal" :in-theory
              (e/d (fq468-kv-stage-native-lane-read-map fq468-kv-stage-native-lane-read-address
                    fq468-kv-stage-native-lane-read-data fq468-kv-write-native-pin
                    fq468-kv-write-native-pair fq468-kv-write-data-ports-fsm-output-map
                    fq468-projection-tile-pin
                    ,@(fq468-kv-write-lane-read-map-theory
                       (fq468-kv-stage-lane-cases 0 16 "-READ-PORTS-FSM-OUTPUT-MAP")))
                   (lhs-eval-zx lhs-eval-zx-of-cons nth))
              :do-not-induct t))
     :rule-classes nil)))

(defthm fq468-g50-kv-write-samples-the-addressed-physical-lane
  (let* ((outs (fq468-outputs envs initst))
         (address (fq468-kv-write-native-pin 'address k outs))
         (cell (fq468-kv-stage-native-lane-cell lane address k outs)))
    (implies (and (member-equal lane '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
                  (fq468-kv-stage-native-lane-read-clock lane k envs outs)
                  (integerp cell))
             (equal (fq468-kv-write-native-pair lane k outs) cell)))
  :hints (("Goal"
           :use (fq468-g50-kv-stage-read-port-returns-the-sampled-lane-cell
                 (:instance fq468-kv-write-pair-probes-are-the-physical-lane-read-ports
                   (outs (fq468-outputs envs initst))))
           :in-theory (disable fq468-outputs fq468-kv-write-native-pin fq468-kv-write-native-pair
                               fq468-kv-stage-native-lane-read-clock fq468-kv-stage-native-lane-cell
                               fq468-kv-stage-native-lane-read-address fq468-kv-stage-native-lane-read-data
                               member-equal acl2::member-of-cons)
           :do-not-induct t))
  :rule-classes nil)
