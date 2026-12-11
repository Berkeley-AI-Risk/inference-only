(in-package "SV")
(include-book "fit03-source"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-packet-inputs*
  '("rst_n" "rx_valid" "sending" "rx_index" "opcode" "low_byte" "high_byte" "checksum"
    "rx_byte" "wait_clocks" "length" "core_busy" "sample_busy" "done" "winner"))

(defun s03-settle-service-drivers (fields equations)
  (if (endp fields) equations
    (let* ((name (caar fields))
           (expression (s14-module-driver name (cadar fields) *s03-service*))
           (value (with-fast-alist equations (svex-rewrite-top (svex-compose expression equations)))))
      (s03-settle-service-drivers (cdr fields) (acons name value equations)))))

(defconst *s03-packet-fields*
  '(("byte_in" 1) ("settings" 1) ("packet" 1) ("timed_out" 1) ("valid_crc" 1)
    ("normal" 1) ("argument" 12) ("clear" 1) ("busy" 1) ("append_ok" 1)
    ("start" 1) ("seed_write" 1) ("respond" 1) ("response_token" 9) ("kind" 8)))

(defconst *s03-packet-drivers*
  (s03-settle-service-drivers *s03-packet-fields* (s14-symbolic-wires *s03-packet-inputs*)))
(defconst *s03-packet-equations*
  (s14-rhs-list '(("timed_out" 1) ("clear" 1) ("append_ok" 1) ("start" 1)
                  ("seed_write" 1) ("respond" 1) ("response_token" 9) ("kind" 8))
                *s03-packet-drivers*))

(defun s03-packet-interface (rst valid sending index opcode lo hi crc rx wait length
                                core-busy sampler-busy done winner)
  (let ((env (pairlis$ *s03-packet-inputs*
                       (list rst valid sending index opcode lo hi crc rx wait length
                             core-busy sampler-busy done winner))))
    (svexlist-eval *s03-packet-equations* env)))

; This decoder works on the byte and parser-state cut. A subsequent history
; invariant must connect that cut to the reference's partial packet and UART.
(defun s03-packet-controls (rst valid sending index opcode lo hi crc rx wait length
                                 core-busy sampler-busy done winner)
  (let* ((bytep (and (eql rst 1) (eql valid 1) (eql sending 0)))
         (settings (and (<= 2 index) (eql opcode 3)))
         (packet (and bytep (eql index (if settings 19 4))))
         (timeout (and (eql rst 1) (eql sending 0) (eql valid 0) settings (eql wait 9359)))
         (crc-ok (eql crc rx))
         (normal (and packet (not settings) crc-ok (< hi 16) (<= opcode 2)))
         (argument (+ lo (ash (loghead 4 hi) 8)))
         (idle (and (eql core-busy 0) (eql sampler-busy 0)))
         (cancel (and normal (eql opcode 2) (eql argument 0)))
         (appendp (and normal idle (eql opcode 0) (< argument 512) (< length 128)))
         (start (and normal idle (eql opcode 1) (eql argument 0) (< 0 length) (<= length 128)))
         (seed (and packet settings crc-ok idle (eql lo 2) (eql length 0)))
         (respond (or cancel (eql done 1) (and idle (or timeout (and packet (not start))))))
         (token (cond ((eql done 1) winner) (seed 2) (t 0)))
         (kind (cond (cancel #x82) ((eql done 1) #x81) ((or timeout (not crc-ok)) #xcf)
                     (seed #x83) (settings (if (<= lo 3) #xc3 #xcf))
                     ((not normal) #xcf) (appendp #x80) (t (logior #xc0 opcode)))))
    (list (if timeout 1 0) (if cancel 1 0) (if appendp 1 0) (if start 1 0)
          (if seed 1 0) (if respond 1 0) token kind)))

(fgl::def-fgl-thm stories260k-fit03-source-packet-cut-controls
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait) (unsigned-byte-p 8 length)
                (bitp core-busy) (bitp sampler-busy) (bitp done) (unsigned-byte-p 9 winner))
           (equal (s03-packet-interface rst valid sending index opcode lo hi crc rx wait length
                                        core-busy sampler-busy done winner)
                  (s03-packet-controls rst valid sending index opcode lo hi crc rx wait length
                                       core-busy sampler-busy done winner)))
  :rule-classes nil)
