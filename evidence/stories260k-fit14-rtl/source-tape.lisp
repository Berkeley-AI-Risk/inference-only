(in-package "SV")
(include-book "board-pins" :dir :fit14-source-front
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil
              :ttags :all)

(defun s260-rtl-tape-input (port width)
  (s14-module-driver (make-svar :name (cons "tape_ram" port))
                     width *s14-service*))

(defconst *s260-rtl-tape-write-inputs*
  '("rx_index" "opcode" "low_byte" "high_byte" "checksum" "rx_valid"
    "rx_byte" "rst_n" "sending" "busy" "done" "length" "winner"))

(defconst *s260-rtl-tape-write-eqs*
  (let ((env (s14-service-settle
              '(("byte_in" 1) ("packet" 1) ("well_formed" 1)
                ("argument" 12) ("append_ok" 1) ("tape_write_data" 9))
              (s14-symbolic-wires *s260-rtl-tape-write-inputs*))))
    (with-fast-alist env
      (list (svex-rewrite-top (svex-compose (s260-rtl-tape-input "CEA" 1) env))
            (svex-rewrite-top (svex-compose (s260-rtl-tape-input "ADA" 14) env))
            (svex-rewrite-top (svex-compose (s260-rtl-tape-input "DI" 36) env))
            *s14-clear-eq*))))

(assert-event
 (and (member-equal (s14-instance-wire "tape_ram" "CLKA" "clk" 1)
                    (module->aliaspairs *s14-service*))
      (equal (svex-rewrite-top (s260-rtl-tape-input "BLKSELA" 3)) 0)
      (member-equal (s14-instance-wire "core" "cancel" "clear" 1)
                    (module->aliaspairs *s14-service*))
      (member-equal (s14-instance-wire "core" "done" "done" 1)
                    (module->aliaspairs *s14-service*))
      (subsetp-equal (svexlist-vars *s260-rtl-tape-write-eqs*)
                     *s260-rtl-tape-write-inputs*)))

(defun s260-rtl-tape-write-pins
    (idx op low high checksum valid byte rst sending busy done length winner)
  (let ((env (pairlis$ *s260-rtl-tape-write-inputs*
                       (list idx op low high checksum valid byte rst sending
                             busy done length winner))))
    (with-fast-alist env (svexlist-eval *s260-rtl-tape-write-eqs* env))))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(fgl::def-fgl-thm stories260k-rtl-tape-write-pins-follow-append-or-completion
  (implies (and (unsigned-byte-p 3 idx)
                (unsigned-byte-p 8 op)
                (unsigned-byte-p 8 low)
                (unsigned-byte-p 8 high)
                (unsigned-byte-p 8 checksum)
                (bitp valid)
                (unsigned-byte-p 8 byte)
                (bitp rst) (bitp sending) (bitp busy) (bitp done)
                (unsigned-byte-p 8 length)
                (unsigned-byte-p 9 winner))
    (let* ((token (+ low (* 256 (loghead 4 high))))
           (packetp (and (equal rst 1) (equal valid 1) (equal sending 0)
                         (equal idx 4) (equal checksum byte)
                         (equal high (loghead 4 high))))
           (appendp (and packetp (equal busy 0) (equal op 0)
                         (< token 512) (< length 128)))
           (clearp (and packetp (equal op 2) (equal token 0))))
      (equal (s260-rtl-tape-write-pins idx op low high checksum valid byte rst
                                     sending busy done length winner)
             (list (if (or appendp (equal done 1)) 1 0)
                   (* 8 length)
                   (if (equal done 1) winner (loghead 9 token))
                   (if clearp 1 0)))))
  :rule-classes nil)

; Use the actual source core's output, including its cancel input.
(defun s260-rtl-core-signal (fields env)
  (if (endp fields)
      env
    (let* ((name (car fields))
           (rhs (s14-driver name 1))
           (expr (with-fast-alist env (svex-rewrite-top (svex-compose rhs env)))))
      (s260-rtl-core-signal (cdr fields) (acons name expr env)))))

(defconst *s260-rtl-core-done-inputs*
  '("rst_n" "busy" "cancel" "fault" "op" "age" "pc" "ii" "ni"))
(defconst *s260-rtl-core-done-eq*
  (cdr (assoc-equal "done" (s260-rtl-core-signal
                           '("live" "slow" "final_age" "store" "done")
                           (s14-symbolic-wires *s260-rtl-core-done-inputs*)))))
(assert-event (subsetp-equal (svex-vars *s260-rtl-core-done-eq*)
                             *s260-rtl-core-done-inputs*))

(defun s260-rtl-core-done (rst busy cancel fault op age pc ii ni)
  (let ((env (pairlis$ *s260-rtl-core-done-inputs*
                       (list rst busy cancel fault op age pc ii ni))))
    (with-fast-alist env (svex-eval *s260-rtl-core-done-eq* env))))

(fgl::def-fgl-thm stories260k-rtl-reset-or-clear-suppresses-core-done
  (implies (and (bitp rst) (bitp busy) (bitp cancel) (bitp fault)
                (unsigned-byte-p 4 op) (unsigned-byte-p 7 age)
                (unsigned-byte-p 8 pc) (unsigned-byte-p 10 ii)
                (unsigned-byte-p 10 ni))
    (equal (s260-rtl-core-done rst busy cancel fault op age pc ii ni)
           (if (and (equal rst 1) (equal busy 1) (equal cancel 0)
                    (equal fault 0) (equal pc 103) (equal (+ ii 1) ni)
                    (equal age (if (or (equal op 9) (equal op 11)) 127 7)))
               1 0)))
  :rule-classes nil)

(defun s260-rtl-tape-write-from-core
    (idx op low high checksum valid byte rst sending busy
     fault scalar-op age pc ii ni length winner)
  (let* ((clear (nth 3 (s260-rtl-tape-write-pins idx op low high checksum valid
                                                byte rst sending busy 0 length winner)))
         (done (s260-rtl-core-done rst busy clear fault scalar-op age pc ii ni)))
    (take 3 (s260-rtl-tape-write-pins idx op low high checksum valid
                                     byte rst sending busy done length winner))))

(fgl::def-fgl-thm stories260k-rtl-no-tape-write-on-reset-or-clear
  (implies (and (unsigned-byte-p 3 idx) (unsigned-byte-p 8 op)
                (unsigned-byte-p 8 low) (unsigned-byte-p 8 high)
                (unsigned-byte-p 8 checksum) (bitp valid)
                (unsigned-byte-p 8 byte) (bitp rst) (bitp sending)
                (bitp busy) (bitp fault) (unsigned-byte-p 4 scalar-op)
                (unsigned-byte-p 7 age) (unsigned-byte-p 8 pc)
                (unsigned-byte-p 10 ii) (unsigned-byte-p 10 ni)
                (unsigned-byte-p 8 length) (unsigned-byte-p 9 winner)
                (or (equal rst 0)
                    (and (equal rst 1) (equal idx 4) (equal op 2)
                         (equal valid 1) (equal sending 0)
                         (equal checksum byte) (equal low 0) (equal high 0))))
    (equal (car (s260-rtl-tape-write-from-core
                 idx op low high checksum valid byte rst sending busy
                 fault scalar-op age pc ii ni length winner))
           0))
  :rule-classes nil)

(assert-event
 (and (equal (svex-eval (s14-net-driver "op" 4) '(("pc" . 103))) 12)
      (equal (svex-eval (s14-net-driver "ni" 10) '(("pc" . 103))) 512)))

(fgl::def-fgl-thm stories260k-rtl-terminal-tape-write-retains-slot-128
  (implies (and (unsigned-byte-p 3 idx) (unsigned-byte-p 8 op)
                (unsigned-byte-p 8 low) (unsigned-byte-p 8 high)
                (unsigned-byte-p 8 checksum) (unsigned-byte-p 8 byte)
                (bitp valid) (bitp sending)
                (unsigned-byte-p 9 winner)
                (not (and (equal idx 4) (equal op 2)
                          (equal valid 1) (equal sending 0)
                          (equal checksum byte) (equal low 0) (equal high 0))))
    (equal (s260-rtl-tape-write-from-core
            idx op low high checksum valid byte 1 sending 1
            0 12 7 103 511 512 128 winner)
           (list 1 (* 8 128) winner)))
  :rule-classes nil)
