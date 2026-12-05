(in-package "SV")
(include-book "fixed-ports" :dir :fit14-accepted
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-parser-inputs"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-parser-compiled-groups (groups env)
  (if (endp groups) nil
    (cons (s14-native-pack-bits (s14-native-lookup (car groups) env))
          (ts-parser-compiled-groups (cdr groups) env))))

(defconst *ts-parser-equations*
  (let* ((env (s14-native-compile *ts-parser-gates* (s14-model-native-cuts *ts-parser-cuts* nil)))
         (values (ts-parser-compiled-groups *ts-parser-groups* env)))
    (prog2$ (fast-alist-free env) values)))

(defun ts-fitted-parser-edge (index op low high rx crc age length cached status
                             valid sending core-busy reset-n phase row)
  (let ((env (pairlis$ '("rx_index" "opcode" "low_byte" "high_byte" "rx_byte" "checksum"
                       "wait_clocks" "length" "cached" "response_kind" "rx_valid" "sending"
                       "core_busy" "service_rst_n" "phase" "row")
                      (list index op low high rx crc age length cached status
                            valid sending core-busy reset-n phase row))))
    (with-fast-alist env (svexlist-eval *ts-parser-equations* env))))

(defun ts-parser-edge-spec (index op low high rx crc age length cached status
                           valid sending core-busy reset-n phase row)
  (let* ((reset (eql reset-n 0))
         (bytep (and (not reset) (eql valid 1) (eql sending 0)))
         (settings (and (<= 2 index) (eql op 3)))
         (packet (and bytep (eql index (if settings 19 4))))
         (timeout (and (not reset) settings (eql sending 0) (eql valid 0) (eql age 9359)))
         (crc-ok (eql crc rx))
         (normal (and packet (not settings) crc-ok (< high 16) (<= op 2)))
         (argument (+ low (ash (loghead 4 high) 8)))
         (clear (and normal (eql op 2) (eql argument 0)))
         (idle (and (eql core-busy 0) (eql phase 0)))
         (appendp (and normal idle (eql op 0) (< argument 512) (< length 128)))
         (step (and normal idle (eql op 1) (eql argument 0) (< 0 length) (<= length 128)))
         (seed (and packet settings crc-ok idle (eql low 2) (eql length 0)))
         (commit (and (not reset) (not clear) (eql phase 9) (eql row 511)))
         (respond (or clear commit (and idle (or timeout (and packet (not step))))))
         (kind (cond (clear #x82) (commit #x81) ((or timeout (not crc-ok)) #xcf)
                     (seed #x83) (settings (if (<= low 3) #xc3 #xcf))
                     ((not normal) #xcf) (appendp #x80) (t (logior #xc0 op))))
         (capture (and bytep (not packet) (not (eql index 0))))
         (magic (and bytep (eql index 0) (eql rx #xa5))))
    (list (if respond 1 0)
          (cond ((or reset respond timeout packet) 0) (magic 1)
                (capture (loghead 5 (1+ index))) (t index))
          (cond (reset 0) ((and capture (eql index 1)) rx) (t op))
          (cond (reset 0) ((and capture (eql index 2)) rx) (t low))
          (cond (reset 0) ((and capture (<= 3 index) (not settings)) rx) (t high))
          (cond (reset 0) (magic (acl2::tp-crc (list #xa5) 0))
                (capture (acl2::tp-crc (list rx) crc)) (t crc))
          (if (and (not reset) settings (not bytep) (not timeout))
              (loghead 14 (1+ age)) 0)
          (cond ((or reset clear) 0) ((or appendp commit) (loghead 8 (1+ length))) (t length))
          (cond ((or reset clear) 0) (commit (loghead 7 length)) (t cached))
          (logand #xcb (cond (reset 0) (respond kind) (t status))))))

(fgl::def-fgl-thm ts-fitted-parser-deadline-and-status-transition
  (implies (and (unsigned-byte-p 5 index) (unsigned-byte-p 8 op)
                (unsigned-byte-p 8 low) (unsigned-byte-p 8 high)
                (unsigned-byte-p 8 rx) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 14 age) (unsigned-byte-p 8 length)
                (unsigned-byte-p 7 cached) (unsigned-byte-p 8 status)
                (bitp valid) (bitp sending) (bitp core-busy) (bitp reset-n)
                (unsigned-byte-p 4 phase) (unsigned-byte-p 9 row))
           (equal (ts-fitted-parser-edge index op low high rx crc age length cached status
                                         valid sending core-busy reset-n phase row)
                  (ts-parser-edge-spec index op low high rx crc age length cached status
                                       valid sending core-busy reset-n phase row)))
  :rule-classes nil)
