(in-package "SV")
(include-book "routed-completion-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-control-reset-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(defun m5ds-frame-from-received-words (idx op low high valid byte)
 (mv-let (frame remaining) (acl2::tp-packet (and (equal valid 1) byte) (s14-prefix idx op low high))
  (declare (ignore remaining)) frame))
(local (defthmd m5ds-frame-contains-the-original-four-saved-bytes-and-the-final-byte
 (implies (unsigned-byte-p 8 byte)
   (equal (m5ds-frame-from-received-words idx op low high valid byte)
      (if (and (equal valid 1) (equal idx 4)) (list 165 op low high byte) nil)))
 :hints (("Goal" :in-theory (enable m5ds-frame-from-received-words s14-prefix acl2::tp-packet unsigned-byte-p)))))
(defthmd m5ds-original-append-command-is-precisely-the-saved-checksum-opcode-and-token
 (let ((frame (m5ds-frame-from-received-words idx op low high valid byte)))
  (implies (and (s14-parser-valid idx op low high checksum) (unsigned-byte-p 8 byte))
    (and (equal (and (equal (acl2::tp-kind frame) 0) (< (acl2::tp-token frame) 512))
                (and (equal valid 1) (equal idx 4) (equal byte checksum) (equal op 0) (< high 2)))
         (implies (equal (acl2::tp-kind frame) 0) (equal (acl2::tp-token frame) (+ low (* 256 high)))))))
 :hints (("Goal" :cases ((equal idx 4) (equal valid 1))
    :in-theory (e/d (m5ds-frame-contains-the-original-four-saved-bytes-and-the-final-byte s14-parser-valid
              s14-prefix acl2::tp-kind acl2::tp-token unsigned-byte-p)
             (acl2::tp-crc m5ds-frame-from-received-words)) :do-not-induct t)))
(local (defthmd m5ds-command-width-projection
 (implies (member-equal width '(1 2 3 7 8 9))
  (equal (svex-eval (s14-public-limit-term width rhs) env) (4vec-concat width (svex-eval rhs env) 0)))
 :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval svex-apply)))))
(local (defthmd m5ds-command-svar-projection
 (equal (svex-eval (svex-var name) env) (svex-env-lookup name env))
 :hints (("Goal" :in-theory (enable svex-eval)))))
(local (defthmd m5ds-previous-service-register-is-the-native-word
 (implies (member-equal (caddr row) '(1 2 3 7 8 9))
  (equal (svex-eval (s14-public-previous-term row) prior) (m5d-kv-entry-count (cadr row) (caddr row) prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-public-previous-term m5ds-command-width-projection m5ds-command-svar-projection m5d-kv-entry-count) (theory 'minimal-theory))))))
(defun m5ds-original-field-words (rows prior)
 (if (endp rows) nil
  (cons (m5d-kv-entry-count (cadar rows) (caddar rows) prior) (m5ds-original-field-words (cdr rows) prior))))
(defun m5ds-command-field-widths (rows)
 (if (atom rows) t (and (member-equal (caddar rows) '(1 2 3 7 8 9)) (m5ds-command-field-widths (cdr rows)))))
(local (defthmd m5ds-all-owner-fields-are-raw-native-words
 (implies (m5ds-command-field-widths rows) (equal (s14-public-read-fields rows prior) (m5ds-original-field-words rows prior)))
 :hints (("Goal" :induct (m5ds-command-field-widths rows)
     :in-theory (e/d (m5ds-command-field-widths s14-public-read-fields m5ds-original-field-words m5ds-previous-service-register-is-the-native-word)
          (s14-public-previous-term m5d-kv-entry-count svex-eval))))))
(defthmd m5ds-original-parser-bits-are-the-five-decoder-words
 (equal (s14-native-parser-view prior)
   (list (m5d-kv-entry-count "rx_index" 3 prior) (m5d-kv-entry-count "opcode" 8 prior)
         (m5d-kv-entry-count "low_byte" 8 prior) (m5d-kv-entry-count "high_byte" 8 prior) (m5d-kv-entry-count "checksum" 8 prior)))
 :hints (("Goal" :in-theory (union-theories '(s14-native-parser-view m5ds-all-owner-fields-are-raw-native-words
      m5ds-original-field-words (:e m5ds-command-field-widths) (:e m5ds-original-field-words) (:e car) (:e cdr) (:e endp))
         (theory 'minimal-theory)) :do-not-induct t)))
(defthmd m5ds-native-receiver-publishes-the-old-valid-bit-and-byte
 (let ((rx (s14-fitted-receiver-view prior)))
  (and (equal (nth 6 rx) (m5d-kv-entry-count "rx_valid" 1 prior))
       (equal (nth 7 rx) (m5d-kv-entry-count "rx_byte" 8 prior))
       (equal (nth 6 (s14-rx-decode rx))
              (and (equal (m5d-kv-entry-count "rx_valid" 1 prior) 1) (m5d-kv-entry-count "rx_byte" 8 prior)))))
 :hints (("Goal" :in-theory (union-theories '(s14-fitted-receiver-view m5ds-all-owner-fields-are-raw-native-words s14-rx-decode
      m5ds-original-field-words (:e m5ds-command-field-widths) (:e m5ds-original-field-words) (:e car) (:e cdr) (:e endp)
      nth (:e zp) (:e binary-+) (:e eql) car-cons cdr-cons)
         (theory 'minimal-theory)) :do-not-induct t)))
