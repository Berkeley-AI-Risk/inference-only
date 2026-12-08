(in-package "SV")

(include-book "source-command-dispatch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-parked-metadata-defined
 (implies (and (s14-parser-valid idx op lo hi crc) (unsigned-byte-p 8 byte) (bitp valid) (bitp sending) (unsigned-byte-p 8 length))
   (b* ((p (s260-table-meta (s14-parser-env idx op lo hi crc valid byte 1 sending 0 0 length) winner cached addr)))
       (and (unsigned-byte-p 8 (car p)) (equal (cadr p) 0))))
 :rule-classes nil)
(fgl::def-fgl-thm s260-small-packet-token-fits
 (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
               (< (acl2::tp-token (list 165 op lo hi byte)) 512))
    (equal (loghead 9 (logapp 8 lo hi)) (acl2::tp-token (list 165 op lo hi byte))))
 :rule-classes nil)
(defthm s260-accepted-append-word
 (let ((frame (list 165 op lo hi byte)))
   (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 op) (unsigned-byte-p 8 byte)
                 (eql (car (s260-reference-actions frame 0 0 length)) 1))
       (equal (loghead 9 (logapp 8 lo hi)) (acl2::tp-token frame))))
 :hints (("Goal" :use (s260-small-packet-token-fits)
          :in-theory (union-theories '(s260-reference-actions (:e eql) car-cons) (theory 'minimal-theory))))
 :rule-classes nil)
(defthmd s260-parked-argument-on-frame
 (let ((frame (s260-parser-frame idx op lo hi byte valid 1 sending)))
   (implies (and (s14-parser-valid idx op lo hi crc) (unsigned-byte-p 8 byte)
                 (eql (car (s260-reference-actions frame 0 0 length)) 1))
       (equal (loghead 9 (logapp 8 lo hi)) (acl2::tp-token frame))))
 :hints (("Goal" :cases ((s260-command-complete-p idx valid 1 sending) byte)
          :use (s260-accepted-append-word (:instance s260-parser-completed-frame (rst 1)))
          :in-theory (union-theories '(s14-parser-valid (:e s260-reference-actions) s260-reference-actions
                    (:e s260-packet-kind-p) (:e eql) (:e acl2::tp-token) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-parser-tape-word (s)
  (loghead 9 (logapp 8 (nth 2 (cadr s)) (nth 3 (cadr s)))))
(defthmd s260-parked-parser-port-properties
 (let* ((frame (s260-command-frame (s14-front-view s) i)) (meta (s260-table-meta (s14-front-env s i) winner cached addr)))
   (implies (and (s14-frontp s) (s14-control-samplep i) (eql (nth 0 i) 1) (eql (nth 3 i) 0) (eql (nth 4 i) 0))
     (and (unsigned-byte-p 8 (car meta)) (equal (cadr meta) 0)
          (unsigned-byte-p 8 (nth 2 (cadr s))) (unsigned-byte-p 8 (nth 3 (cadr s)))
          (implies (eql (car (s260-reference-actions frame 0 0 (nth 5 i))) 1)
                   (equal (s260-parser-tape-word s) (acl2::tp-token frame))))))
 :hints (("Goal" :use ((:instance s260-parked-metadata-defined
                    (idx (nth 0 (cadr s))) (op (nth 1 (cadr s))) (lo (nth 2 (cadr s))) (hi (nth 3 (cadr s))) (crc (nth 4 (cadr s)))
                    (byte (nth 7 (car s))) (valid (nth 6 (car s))) (sending (nth 2 i)) (length (nth 5 i)))
                  (:instance s260-parked-argument-on-frame
                    (idx (nth 0 (cadr s))) (op (nth 1 (cadr s))) (lo (nth 2 (cadr s))) (hi (nth 3 (cadr s))) (crc (nth 4 (cadr s)))
                    (byte (nth 7 (car s))) (valid (nth 6 (car s))) (sending (nth 2 i)) (length (nth 5 i))))
         :in-theory (union-theories '(s260-command-frame-from-registered-parser s260-parser-tape-word s14-frontp s14-rxp s14-parserp s14-parser-valid
              s14-rx-widths s14-control-samplep s260-bit-is-unsigned-one s14-front-env) (theory 'minimal-theory)))))
