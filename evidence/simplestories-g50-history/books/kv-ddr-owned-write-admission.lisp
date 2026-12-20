(in-package "SV")

(include-book "kv-ddr-write-admission-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-guard-owned-write" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-write-admission-pin (name k outs)
  (fq468-projection-tile-pin name (fq468-kv-ddr-write-admission-ports-fsm-output-map) k outs))

(defund fq468-kv-ddr-write-admission-clock (k envs outs)
  (and (natp k) (< k (len envs))
       (lhprobe-constraintlist-overridemux-eval
        (fq468-kv-ddr-write-admission-ports-fsm-constraints) (nthcdr k envs) (nthcdr k outs))
       (svex-envlists-ovtestsimilar (take 1 (nthcdr k envs)) '(nil))
       (unsigned-byte-p 1 (fq468-kv-ddr-write-admission-pin 'open-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-write-admission-pin 'fifo-ready-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-write-admission-pin 'read-valid-seen k outs))
       (unsigned-byte-p 1 (fq468-kv-ddr-write-admission-pin 'epoch-seen k outs))
       (unsigned-byte-p 3 (fq468-kv-guard-boundary-pin 'request-layer k outs))
       (unsigned-byte-p 12 (fq468-kv-guard-boundary-pin 'request-position k outs))
       (unsigned-byte-p 2 (fq468-kv-guard-boundary-pin 'request-head k outs))
       (unsigned-byte-p 4 (fq468-kv-guard-boundary-pin 'request-word k outs))
       (unsigned-byte-p 19 (fq468-kv-guard-boundary-pin 'request-address k outs))
       (unsigned-byte-p 256 (fq468-kv-guard-boundary-pin 'request-data k outs))))

(defund fq468-kv-ddr-packet-for-record (epoch address record)
  (fq468-kv-ddr-write-packet epoch (first record) (second record) (third record) (fourth record) address (fifth record)))

(defthm fq468-g50-kv-ddr-acceptance-at-the-guard-enqueues-the-boundary-packet
  (let* ((outs (fq468-outputs envs initst))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen k outs))
         (address (fq468-kv-guard-boundary-pin 'request-address k outs))
         (record (fq468-kv-guard-boundary-write k outs)))
    (implies (and (fq468-kv-ddr-write-admission-clock k envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-valid k outs) 1)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready k outs) 1))
             (and (equal (fq468-kv-ddr-write-admission-pin 'request-take k outs) 1)
                  (equal (fq468-kv-ddr-write-admission-pin 'fifo-valid k outs) 1)
                  (equal (fq468-kv-ddr-write-admission-pin 'fifo-ready-seen k outs) 1)
                  (equal (fq468-kv-ddr-write-admission-pin 'fifo-data k outs)
                         (fq468-kv-ddr-packet-for-record epoch address record)))))
  :hints (("Goal"
           :use ((:instance fq468-g50-kv-boundary-admits-the-exact-typed-write-packet-to-its-cdc-source
                   (base-cycle k)))
           :in-theory
           (e/d (fq468-kv-ddr-write-admission-clock fq468-kv-ddr-write-admission-pin
                 fq468-kv-ddr-packet-for-record fq468-kv-guard-boundary-write
                 fq468-kv-guard-boundary-pin fq468-outputs fq468-projection-tile-pin
                 fq468-kv-ddr-write-admission-ports-fsm-output-map
                 fq468-kv-guard-write-boundary-ports-fsm-output-map)
                (fq468-kv-ddr-write-packet fsm-eval g50-candidate-board-fsm lhs-eval-zx lhs-eval-zx-of-cons
                 nth nthcdr take logapp unsigned-byte-p lhprobe-constraintlist-overridemux-eval
                 svex-envlists-ovtestsimilar (:equivalence svex-envlists-ovtestsimilar-is-an-equivalence)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-g50-kv-ddr-packet-retains-the-record-from-the-guard-source-handshake
  (let* ((outs (fq468-outputs envs initst))
         (first-owned (+ 2 k))
         (issue (+ first-owned (* 2 n)))
         (epoch (fq468-kv-ddr-write-admission-pin 'epoch-seen issue outs))
         (address (fq468-kv-guard-boundary-pin 'request-address issue outs)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-guard-write-captured-clock k envs outs)
                  (fq468-kv-guard-owned-write-window n first-owned envs outs)
                  (fq468-kv-guard-boundary-write-clock issue envs outs)
                  (fq468-kv-ddr-write-admission-clock issue envs outs)
                  (equal (fq468-kv-guard-boundary-pin 'request-ready issue outs) 1))
             (and (equal (fq468-kv-ddr-write-admission-pin 'request-take issue outs) 1)
                  (equal (fq468-kv-ddr-write-admission-pin 'fifo-data issue outs)
                         (fq468-kv-ddr-packet-for-record epoch address (fq468-kv-guard-source-write k outs))))))
  :hints (("Goal"
           :use (fq468-g50-kv-guard-boundary-accepts-the-record-from-its-source-handshake
                 (:instance fq468-g50-kv-ddr-acceptance-at-the-guard-enqueues-the-boundary-packet
                   (k (+ 2 k (* 2 n)))))
           :in-theory
           (disable fq468-outputs fq468-kv-guard-write-captured-clock fq468-kv-guard-owned-write-window
                    fq468-kv-guard-boundary-write-clock fq468-kv-ddr-write-admission-clock
                    fq468-kv-ddr-write-admission-pin fq468-kv-guard-boundary-pin fq468-kv-guard-boundary-write
                    fq468-kv-guard-source-write fq468-kv-ddr-packet-for-record)
           :do-not-induct t))
  :rule-classes nil)
