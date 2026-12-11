(in-package "SV")
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-fit03-source-terminal-sample-selects-the-tape-and-response-controls
  (implies (and (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached)
                (unsigned-byte-p 9 winner) (unsigned-byte-p 128 pending-seed))
    (let* ((commands (s03-packet-interface 1 valid sending index opcode lo hi crc rx wait length 0 1 0 winner))
           (clear (nth 1 commands))
           (sampler (svexlist-eval *s03-done-equations*
                      (list (cons "rst_n" 1) (cons "clear" clear)
                            (s14-old-pin "phase" 9) (s14-old-pin "row" 511))))
           (done (car sampler)) (busy (cadr sampler))
           (outputs (s03-packet-interface 1 valid sending index opcode lo hi crc rx wait length 0 busy done winner))
           (registers (s03-parser-register-next 1 valid sending index opcode lo hi crc rx wait length
                                                 0 busy done winner pending-seed cached)))
      (and (equal busy 1)
           (equal (nth 1 outputs) clear)
           (equal (nth 2 outputs) 0)
           (equal (nth 3 outputs) 0)
           (equal (nth 4 outputs) 0)
           (equal (nth 5 outputs) 1)
           (if (equal clear 1)
             (and (equal done 0) (equal (nth 6 outputs) 0) (equal (nth 7 outputs) #x82)
                  (equal (nth 7 registers) 0) (equal (nth 8 registers) 0))
             (and (equal done 1) (equal (nth 6 outputs) winner) (equal (nth 7 outputs) #x81)
                  (equal (nth 7 registers) (loghead 8 (1+ length)))
                  (equal (nth 8 registers) length))))))
  :rule-classes nil)
