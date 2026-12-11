(in-package "SV")
(include-book "source-settings-capture-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-from-receiver"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reference-settings-payload-bytes-at-edge (partial byte)
  (if (and byte (equal (cadr partial) 3) (<= 3 (len partial)) (< (len partial) 19))
      (list byte)
    nil))

(local (defthmd s03-the-matching-parser-state-selects-reference-settings-payload-positions
  (implies (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
    (iff (and (equal opcode 3) (<= 3 index) (not (equal index 19)))
         (and (equal (cadr partial) 3) (<= 3 (len partial)) (< (len partial) 19))))
  :hints (("Goal"
           :in-theory (enable s03-parser-prefix-matches-registers-p s03-parser-prefix-p nth)))))

(defthm stories260k-fit03-the-physical-settings-capture-selects-the-reference-payload-byte-from-the-actual-receiver
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (byte (nth 6 (s14-rx-decode receiver)))
       (inputs (s03-measured-paths *s03-settings-contact-paths* pre)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (s03-physical-packet-header-state-p pre partial wait length core-busy sampler-busy done winner))
      (equal (s03-settings-byte-captured-on-edge inputs)
             (s03-reference-settings-payload-bytes-at-edge partial byte))))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
                 (:instance s03-the-matching-parser-state-selects-reference-settings-payload-positions
                            (index (svex-env-lookup "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (svex-env-lookup "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (lo (svex-env-lookup "low_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (hi (svex-env-lookup "high_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (crc (svex-env-lookup "checksum" (mv-nth 1 (s03-configured-source-edge prior pins common))))))
           :in-theory (union-theories '(s03-physical-packet-header-state-p s03-settings-byte-captured-on-edge
                                        s03-settings-captures-byte-p s03-reference-settings-payload-bytes-at-edge
                                        s03-measured-paths car-cons cdr-cons nth cons-equal bitp
                                        unsigned-byte-p integer-range-p natp
                                        (:e svar) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
