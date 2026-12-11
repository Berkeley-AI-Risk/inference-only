(in-package "SV")
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-fit03-source-packet-lengths-are-independent-of-four-state-seed-payload
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
                (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner)
                (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                (unsigned-byte-p 8 cached))
    (let ((registers (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                               core-busy sampler-busy done winner
                                               (4vec seed-upper seed-lower) cached))
          (reference (s03-parser-register-spec rst valid sending index opcode lo hi crc rx wait length
                                                core-busy sampler-busy done winner 0 cached)))
      (equal (nthcdr 7 registers) (nthcdr 7 reference))))
  :rule-classes nil)

(fgl::def-fgl-thm stories260k-fit03-source-packet-prefix-steps-with-unknown-payload-and-inactive-winner
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
                (bitp core-busy) (bitp sampler-busy) (unsigned-byte-p 8 cached)
                (unsigned-byte-p 9 winner-upper) (unsigned-byte-p 9 winner-lower)
                (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower))
    (let ((registers (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                               core-busy sampler-busy 0 (4vec winner-upper winner-lower)
                                               (4vec seed-upper seed-lower) cached))
          (reference (s03-parser-register-spec rst valid sending index opcode lo hi crc
                                                (if (equal valid 1) rx 0) wait length
                                                core-busy sampler-busy 0 0 0 cached)))
      (equal (take 6 registers) (take 6 reference))))
  :rule-classes nil)
