(in-package "SV")
(include-book "source-parser-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-saved-fields"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sample-commit-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defthmd s03-observed-parser-update-uses-the-extracted-register-equations
  (equal (s03-update-observed-parser-state
          (list rst valid sending index opcode lo hi crc rx wait length
                core-busy sampler-busy done winner pending cached))
         (s03-parser-register-next rst valid sending index opcode lo hi crc rx wait length
                                   core-busy sampler-busy done winner pending cached))
  :hints (("Goal"
           :in-theory (union-theories '(s03-update-observed-parser-state s03-parser-register-next (:e append))
                                      (theory 'minimal-theory)))))

(fgl::def-fgl-thm s03-binary-parser-commit-and-clear-lengths
  (implies (and (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached)
                (unsigned-byte-p 9 winner))
    (let* ((commands (s03-packet-interface 1 valid sending index opcode lo hi crc rx wait length 0 1 0 winner))
           (clear (nth 1 commands))
           (done (if (equal clear 0) 1 0))
           (next (s03-parser-register-spec 1 valid sending index opcode lo hi crc rx wait length
                                           0 1 done winner 0 cached)))
      (equal (nthcdr 7 next) (if (equal clear 1) '(0 0) (list (loghead 8 (1+ length)) length)))))
  :rule-classes nil)

(defthm stories260k-fit03-source-terminal-lengths-update-with-four-state-pending-seed
  (let* ((edge (s03-source-edge env))
         (pre (mv-nth 1 edge))
         (post (mv-nth 2 edge))
         (clear (nth 1 (s03-packet-interface 1 valid sending index opcode lo hi crc rx wait length 0 1 0 winner)))
         (done (if (equal clear 0) 1 0)))
    (implies (and (bitp valid) (bitp sending) (unsigned-byte-p 5 index)
                  (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi)
                  (unsigned-byte-p 8 crc) (unsigned-byte-p 8 rx) (unsigned-byte-p 14 wait)
                  (unsigned-byte-p 8 length) (unsigned-byte-p 8 cached)
                  (unsigned-byte-p 9 winner) (unsigned-byte-p 128 seed-upper) (unsigned-byte-p 128 seed-lower)
                  (equal (s03-measured-paths *s03-parser-input-and-state-paths* pre)
                         (list 1 valid sending index opcode lo hi crc rx wait length 0 1 done winner
                               (4vec seed-upper seed-lower) cached)))
      (equal (nthcdr 7 (s03-measured-paths *s03-parser-output-state-paths* post))
             (if (equal clear 1) '(0 0) (list (loghead 8 (1+ length)) length)))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
                 s03-binary-parser-commit-and-clear-lengths
                 (:instance stories260k-fit03-source-packet-lengths-are-independent-of-four-state-seed-payload
                            (rst 1) (sampler-busy 1) (core-busy 0)
                            (done (if (equal (nth 1 (s03-packet-interface 1 valid sending index opcode lo hi crc rx wait
                                                                         length 0 1 0 winner)) 0) 1 0))))
           :in-theory (union-theories '(s03-observed-parser-update-uses-the-extracted-register-equations
                                       (:e unsigned-byte-p) (:e bitp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
