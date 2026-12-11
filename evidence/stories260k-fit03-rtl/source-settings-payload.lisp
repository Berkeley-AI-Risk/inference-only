(in-package "SV")
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-seed-capture-byte (byte prior)
  (4vec (logapp 120 (logtail 8 (4vec->upper prior)) byte)
        (logapp 120 (logtail 8 (4vec->lower prior)) byte)))

(fgl::def-fgl-thm stories260k-fit03-source-settings-captures-one-byte-even-with-unknown-payload
  (implies (and (unsigned-byte-p 5 index) (<= 3 index) (< index 19)
                (unsigned-byte-p 8 byte)
                (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower))
    (let* ((prior (4vec upper lower))
           (env (list (cons "rst_n" 1) (cons "rx_valid" 1) (cons "sending" 0)
                      (cons "rx_index" index) (cons "opcode" 3) (cons "rx_byte" byte)
                      (cons "pending_seed" prior))))
      (equal (svex-eval (nth 6 *s03-parser-register-equations*) env)
             (s03-seed-capture-byte byte prior))))
  :rule-classes nil)

(defun s03-seed-payload-capture (bytes prior)
  (if (endp bytes) (4vec-fix prior)
    (s03-seed-payload-capture (cdr bytes) (s03-seed-capture-byte (car bytes) prior))))

(defun s03-seed-payload-little-endian (bytes)
  (if (endp bytes) 0
    (+ (nfix (car bytes)) (ash (s03-seed-payload-little-endian (cdr bytes)) 8))))

(fgl::def-fgl-thm stories260k-fit03-source-sixteen-settings-bytes-define-the-whole-seed
  (implies (and (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower)
                (unsigned-byte-p 8 b0) (unsigned-byte-p 8 b1)
                (unsigned-byte-p 8 b2) (unsigned-byte-p 8 b3)
                (unsigned-byte-p 8 b4) (unsigned-byte-p 8 b5)
                (unsigned-byte-p 8 b6) (unsigned-byte-p 8 b7)
                (unsigned-byte-p 8 b8) (unsigned-byte-p 8 b9)
                (unsigned-byte-p 8 b10) (unsigned-byte-p 8 b11)
                (unsigned-byte-p 8 b12) (unsigned-byte-p 8 b13)
                (unsigned-byte-p 8 b14) (unsigned-byte-p 8 b15))
    (let ((bytes (list b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15)))
      (equal (s03-seed-payload-capture bytes (4vec upper lower))
             (s03-seed-payload-little-endian bytes))))
  :rule-classes nil)
