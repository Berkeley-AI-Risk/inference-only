(in-package "SV")
(include-book "source-sample-response-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-launch-positions"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-measured-valid-step-contact-p (pre crc wait length winner)
  (and (unsigned-byte-p 8 crc) (unsigned-byte-p 14 wait)
       (unsigned-byte-p 8 length) (< 0 length) (<= length 128)
       (unsigned-byte-p 9 winner)
       (equal (s03-measured-paths *s03-packet-inputs* pre)
              (list 1 1 0 4 1 0 0 crc crc wait length 0 0 0 winner))))

(local (fgl::def-fgl-thm s03-the-checked-parser-equations-launch-an-idle-valid-step-at-the-crc-byte
  (implies (and (unsigned-byte-p 8 crc) (unsigned-byte-p 14 wait)
                (unsigned-byte-p 8 length) (< 0 length) (<= length 128) (unsigned-byte-p 9 winner))
    (equal (s03-packet-observed-control-values (list 1 1 0 4 1 0 0 crc crc wait length 0 0 0 winner))
           '(0 0 0 1 0 0 0 #xc1)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-valid-idle-step-crc-launches-the-core-without-an-immediate-reply
  (let ((pre (mv-nth 1 (s03-source-edge env))))
    (implies (s03-measured-valid-step-contact-p pre crc wait length winner)
      (equal (s03-measured-paths *s03-packet-output-paths* pre)
             '(0 0 0 1 0 0 0 #xc1))))
  :hints (("Goal"
           :use (stories260k-fit03-source-packet-output-contacts-use-the-measured-byte-and-control-state
                 s03-the-checked-parser-equations-launch-an-idle-valid-step-at-the-crc-byte)
           :in-theory (union-theories '(s03-measured-valid-step-contact-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
