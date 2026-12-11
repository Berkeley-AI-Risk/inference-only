(in-package "SV")
(include-book "source-packet"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-parser-register-fields*
  '(("rx_index" 5) ("opcode" 8) ("low_byte" 8) ("high_byte" 8) ("checksum" 8)
    ("wait_clocks" 14) ("pending_seed" 128) ("length" 8) ("cached" 8)))

(defconst *s03-parser-register-equations*
  (s14-rhs-list
   *s03-parser-register-fields*
   (s03-settle-service-drivers
    *s03-parser-register-fields*
    (list* (cons "clk" 1) (s14-old-pin "clk" 0)
           (s14-old-pin "pending_seed" "pending_seed")
           (s14-old-pin "cached" "cached")
           (s14-delay-vars *s03-packet-drivers*)))))

(defun s03-parser-register-next (rst valid sending index opcode lo hi crc rx wait length
                                    core-busy sampler-busy done winner pending-seed cached)
  (let ((env (pairlis$ (append *s03-packet-inputs* '("pending_seed" "cached"))
                        (list rst valid sending index opcode lo hi crc rx wait length
                              core-busy sampler-busy done winner pending-seed cached))))
    (svexlist-eval *s03-parser-register-equations* env)))

(defun s03-parser-register-spec (rst valid sending index opcode lo hi crc rx wait length
                                    core-busy sampler-busy done winner pending-seed cached)
  (let* ((outputs (s03-packet-controls rst valid sending index opcode lo hi crc rx wait length
                                        core-busy sampler-busy done winner))
         (bytep (and (eql rst 1) (eql valid 1) (eql sending 0)))
         (settings (and (<= 2 index) (eql opcode 3)))
         (packet (and bytep (eql index (if settings 19 4))))
         (reset (eql rst 0))
         (timeout (eql (nth 0 outputs) 1))
         (clear (eql (nth 1 outputs) 1))
         (appendp (eql (nth 2 outputs) 1))
         (respond (eql (nth 5 outputs) 1))
         (capture (and bytep (not packet) (not (eql index 0))))
         (magic (and bytep (eql index 0) (eql rx #xa5))))
    (list
     (cond ((or reset respond timeout packet) 0)
           (magic 1) (capture (loghead 5 (1+ index))) (t index))
     (cond (reset 0) ((and capture (eql index 1)) rx) (t opcode))
     (cond (reset 0) ((and capture (eql index 2)) rx) (t lo))
     (cond (reset 0) ((and capture (< 2 index) (not settings)) rx) (t hi))
     (cond (reset 0) (magic (acl2::tp-crc (list #xa5) 0))
           (capture (acl2::tp-crc (list rx) crc)) (t crc))
     (if (and (not reset) settings (not bytep) (not timeout)) (loghead 14 (1+ wait)) 0)
     (if (and capture (< 2 index) settings)
         (+ (ash rx 120) (ash pending-seed -8)) pending-seed)
     (cond ((or reset clear) 0) ((or (eql done 1) appendp) (loghead 8 (1+ length))) (t length))
     (cond ((or reset clear) 0) ((eql done 1) length) (t cached)))))

(fgl::def-fgl-thm stories260k-fit03-source-packet-cut-registers
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
                (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner)
                (unsigned-byte-p 128 pending-seed) (unsigned-byte-p 8 cached))
           (equal (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                            core-busy sampler-busy done winner pending-seed cached)
                  (s03-parser-register-spec rst valid sending index opcode lo hi crc rx wait length
                                            core-busy sampler-busy done winner pending-seed cached)))
  :rule-classes nil)
