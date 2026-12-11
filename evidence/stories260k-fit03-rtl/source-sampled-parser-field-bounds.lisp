(in-package "SV")
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; A reply clears the partial-packet index. A clock inside that reply
; cannot receive another byte, so the settings deadline cannot advance.
(fgl::def-fgl-thm stories260k-fit03-the-physical-parser-register-cut-keeps-defined-fields-and-a-bounded-deadline
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (<= wait 9359)
                (unsigned-byte-p 8 length) (bitp core-busy) (bitp sampler-busy) (bitp done)
                (unsigned-byte-p 9 winner-upper) (unsigned-byte-p 9 winner-lower)
                (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                (unsigned-byte-p 8 cached)
                (implies (equal sending 1) (equal index 0)))
    (let* ((winner (4vec winner-upper winner-lower))
           (next (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                            core-busy sampler-busy done winner
                                            (4vec seed-upper seed-lower) cached))
           (actions (s03-packet-interface rst valid sending index opcode lo hi crc rx wait length
                                           core-busy sampler-busy done winner)))
      (and (unsigned-byte-p 5 (nth 0 next))
           (unsigned-byte-p 8 (nth 1 next)) (unsigned-byte-p 8 (nth 2 next))
           (unsigned-byte-p 8 (nth 3 next)) (unsigned-byte-p 8 (nth 4 next))
           (unsigned-byte-p 14 (nth 5 next)) (<= (nth 5 next) 9359)
           (implies (or (equal sending 1) (equal (nth 5 actions) 1))
                    (equal (nth 0 next) 0)))))
  :rule-classes nil)
