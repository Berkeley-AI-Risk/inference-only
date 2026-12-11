(in-package "SV")
(include-book "source-packet-reference-commands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-receiver-byte"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-inactive-winner"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-observed-packet-cut-is-the-checked-binary-control-interface
  (equal (s03-packet-observed-control-values
             (list rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner))
         (s03-packet-interface rst valid sending index opcode lo hi crc rx wait length core-busy sampler-busy done winner))
  :hints (("Goal"
           :in-theory (union-theories '(s03-packet-observed-control-values s03-packet-interface)
                                      (theory 'minimal-theory))))))

(defund s03-physical-packet-header-state-p (pre partial wait length core-busy sampler-busy done winner)
  (b* (((list rst & sending index opcode lo hi crc & age size core sample finished token)
        (s03-measured-paths *s03-packet-inputs* pre)))
    (and (equal rst 1) (equal sending 0) (equal age wait) (equal size length)
         (equal core core-busy) (equal sample sampler-busy) (equal finished done)
         (implies (equal done 1) (equal token winner))
         (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
         (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
         (unsigned-byte-p 8 crc) (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
         (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner))))

(local (defthmd s03-an-inactive-rx-word-does-not-affect-observable-packet-controls
  (equal (s03-packet-observable-effects
           (s03-packet-controls 1 0 0 index opcode lo hi crc rx wait length core-busy sampler-busy done winner))
         (s03-packet-observable-effects
           (s03-packet-controls 1 0 0 index opcode lo hi crc nil wait length core-busy sampler-busy done winner)))
  :hints (("Goal" :in-theory (enable s03-packet-controls s03-packet-observable-effects nth take)))))

(defthm stories260k-fit03-a-released-physical-packet-clock-uses-the-command-from-the-actual-uart-byte
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (byte (nth 6 (s14-rx-decode receiver)))
       ((mv packet & &) (acl2::ts-parse byte partial wait))
       (actual (s03-measured-paths *s03-packet-output-paths* pre)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (s03-physical-packet-header-state-p pre partial wait length core-busy sampler-busy done winner))
      (equal (s03-packet-observable-effects actual)
             (s03-reference-packet-command-effects packet length core-busy sampler-busy done winner))))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
                 (:instance stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-source-packet-cut-controls
                            (rst 1) (sending 0)
                            (valid (svex-env-lookup "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (rx (svex-env-lookup "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                 (:instance stories260k-fit03-on-a-released-parser-clock-the-command-cut-and-reference-frame-select-the-same-observable-effects
                            (byte (nth 6 (s14-rx-decode (s03-receiver-state prior))))
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                 (:instance s03-an-inactive-rx-word-does-not-affect-observable-packet-controls
                            (rx (svex-env-lookup "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                 (:instance stories260k-fit03-the-observed-packet-control-cut-does-not-read-the-uncommitted-winner-when-done-is-low
                            (rst 1) (sending 0)
                            (valid (svex-env-lookup "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (rx (svex-env-lookup "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (winner (svex-env-lookup "winner" (mv-nth 1 (s03-configured-source-edge prior pins common)))))
                 (:instance stories260k-fit03-the-observed-packet-control-cut-does-not-read-the-uncommitted-winner-when-done-is-low
                            (rst 1) (sending 0)
                            (valid (svex-env-lookup "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (rx (svex-env-lookup "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common))))))
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-configured-source-edge
                                        s03-measured-paths s03-the-observed-packet-cut-is-the-checked-binary-control-interface
                                        unsigned-byte-p integer-range-p natp bitp nth car-cons cdr-cons cons-equal
                                        (:e svar) (:e endp) (:e zp) (:e binary-+) (:e expt))
                                      (theory 'minimal-theory))
           :cases ((equal done 1)
                   (equal (svex-env-lookup "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))) 1))))
  :rule-classes nil)
