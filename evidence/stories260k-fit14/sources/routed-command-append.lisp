(in-package "SV")
(include-book "routed-command-parser" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5ds-five-previous-owner-fields (prior ref)
 (let ((idx (m5d-kv-entry-count "rx_index" 3 prior)) (op (m5d-kv-entry-count "opcode" 8 prior))
       (low (m5d-kv-entry-count "low_byte" 8 prior)) (high (m5d-kv-entry-count "high_byte" 8 prior)))
  (and (equal (and (equal (m5d-kv-entry-count "rx_valid" 1 prior) 1) (m5d-kv-entry-count "rx_byte" 8 prior))
              (nth 6 (acl2::tp-get :rx ref)))
       (equal (s14-prefix idx op low high) (acl2::tp-get :partial ref))
       (equal (m5d-kv-entry-count "busy_Z" 1 prior) (if (acl2::tp-get :plan ref) 1 0))
       (equal (m5d-kv-entry-length prior) (len (acl2::tp-get :tape ref)))
       (equal (m5d-kv-entry-count "sending" 1 prior) (if (acl2::tp-get :tx ref) 1 0)))))
(local (defthmd m5ds-physical-raw-parser-has-a-consistent-checksum
 (implies (s14-native-legal-control-statep prior)
  (and (s14-parser-valid (m5d-kv-entry-count "rx_index" 3 prior) (m5d-kv-entry-count "opcode" 8 prior)
           (m5d-kv-entry-count "low_byte" 8 prior) (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "checksum" 8 prior))
       (unsigned-byte-p 8 (m5d-kv-entry-count "rx_byte" 8 prior))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-legal-control-statep s14-frontp s14-native-front-view s14-rxp s14-rx-widths s14-parserp
         m5ds-original-parser-bits-are-the-five-decoder-words m5ds-native-receiver-publishes-the-old-valid-bit-and-byte
         car-cons cdr-cons nth (:e zp) (:e binary-+)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-raw-owner-delivers-the-reference-frame
 (implies (m5ds-five-previous-owner-fields prior ref)
  (equal (m5ds-frame-from-received-words (m5d-kv-entry-count "rx_index" 3 prior) (m5d-kv-entry-count "opcode" 8 prior)
      (m5d-kv-entry-count "low_byte" 8 prior) (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "rx_valid" 1 prior)
      (m5d-kv-entry-count "rx_byte" 8 prior)) (acl2::m5ds-frame ref)))
 :hints (("Goal" :in-theory (union-theories '(m5ds-frame-from-received-words acl2::m5ds-frame m5ds-five-previous-owner-fields)
           (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5ds-source-append-phase-test
 (implies (equal (car pins) 1)
  (equal (equal (acl2::m5ds-phase pins ref) :append)
         (and (not (acl2::tp-get :tx ref)) (not (acl2::tp-get :plan ref))
              (equal (acl2::tp-kind (acl2::m5ds-frame ref)) 0) (< (acl2::tp-token (acl2::m5ds-frame ref)) 512)
              (< (len (acl2::tp-get :tape ref)) 128))))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5ds-phase (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))
(defthmd m5ds-true-old-parser-words-determine-exact-m1-append-and-argument
 (implies (and (equal (car pins) 1) (s14-native-legal-control-statep prior) (m5ds-five-previous-owner-fields prior ref))
  (and (iff (m5d-tap-command-append-p prior) (equal (acl2::m5ds-phase pins ref) :append)) (m5ds-packet-argument-input pins prior ref)))
 :hints (("Goal" :use (m5ds-physical-raw-parser-has-a-consistent-checksum m5ds-raw-owner-delivers-the-reference-frame
        m5ds-source-append-phase-test
        (:instance m5ds-original-append-command-is-precisely-the-saved-checksum-opcode-and-token
          (idx (m5d-kv-entry-count "rx_index" 3 prior)) (op (m5d-kv-entry-count "opcode" 8 prior))
          (low (m5d-kv-entry-count "low_byte" 8 prior)) (high (m5d-kv-entry-count "high_byte" 8 prior))
          (checksum (m5d-kv-entry-count "checksum" 8 prior)) (valid (m5d-kv-entry-count "rx_valid" 1 prior))
          (byte (m5d-kv-entry-count "rx_byte" 8 prior))))
   :in-theory (union-theories '(m5ds-packet-argument-input m5d-tap-command-append-p m5ds-five-previous-owner-fields
        m5d-kv-entry-length s14-parser-valid (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
