(in-package "SV")
(include-book "source-settings-reference-byte"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-cut-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-seven-settings-clock-words-are-the-measured-parser-contacts
  (equal (s03-measured-paths *s03-settings-contact-paths* pre)
         (list (s260-pin "rst_n" pre) (s260-pin "rx_valid" pre) (s260-pin "sending" pre)
               (s260-pin "rx_index" pre) (s260-pin "opcode" pre)
               (s260-pin "rx_byte" pre) (s260-pin "pending_seed" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-pending-word-singleton-probe-is-the-scalar-contact
  (equal (car (s03-measured-paths '("pending_seed") pre))
         (s260-pin "pending_seed" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-defined-parser-cut-defines-the-settings-capture-inputs
  (implies (s03-parser-inputs-defined-at-clock-p pre)
    (s03-settings-cut-defined-p (s03-measured-paths *s03-settings-contact-paths* pre)))
  :hints (("Goal"
           :use s03-the-seven-settings-clock-words-are-the-measured-parser-contacts
           :in-theory (union-theories '(s03-parser-inputs-defined-at-clock-p s03-settings-cut-defined-p
                                        s260-pin 4vec-p-of-svex-env-lookup car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-pushing-a-settings-byte-produces-a-defined-four-state-word
  (4vec-p (s03-seed-capture-byte byte word))
  :hints (("Goal" :in-theory (enable s03-seed-capture-byte)))))

(local (defthmd s03-a-pending-settings-clock-is-the-fold-of-its-single-byte-or-empty-capture
  (equal (s03-settings-capture-step (list rst valid sending index opcode byte (s260-pin "pending_seed" pre)))
         (s03-seed-payload-capture
            (s03-settings-byte-captured-on-edge (list rst valid sending index opcode byte (s260-pin "pending_seed" pre)))
            (s260-pin "pending_seed" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-settings-capture-step s03-settings-byte-captured-on-edge
                            s03-seed-payload-capture s260-pin
                            s03-pushing-a-settings-byte-produces-a-defined-four-state-word)
                           (s03-settings-captures-byte-p s03-seed-capture-byte svex-env-lookup))))))

(defthmd s03-the-typed-physical-parser-clock-updates-the-saved-settings-word-by-its-measured-capture
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (input (s03-measured-paths *s03-settings-contact-paths* pre))
       (old (s03-pending-settings-word prior)))
    (implies (s03-parser-inputs-defined-at-clock-p pre)
      (and (4vec-p old)
           (unsigned-byte-p 128 (4vec->upper old))
           (unsigned-byte-p 128 (4vec->lower old))
           (equal (s03-pending-settings-word next)
                  (s03-seed-payload-capture (s03-settings-byte-captured-on-edge input) old)))))
  :hints (("Goal"
           :use (s03-saving-and-sampling-the-settings-word-uses-the-same-physical-register
                 (:instance s03-the-seven-settings-clock-words-are-the-measured-parser-contacts
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-pending-word-singleton-probe-is-the-scalar-contact
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-defined-parser-cut-defines-the-settings-capture-inputs
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance stories260k-fit03-the-measured-settings-transition-captures-the-observed-byte-or-preserves-the-pending-seed
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-pending-settings-clock-is-the-fold-of-its-single-byte-or-empty-capture
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (rst (s260-pin "rst_n" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (valid (s260-pin "rx_valid" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (sending (s260-pin "sending" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (index (s260-pin "rx_index" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (opcode (s260-pin "opcode" (mv-nth 1 (s03-configured-source-edge prior pins common))))
                            (byte (s260-pin "rx_byte" (mv-nth 1 (s03-configured-source-edge prior pins common))))))
           :in-theory (union-theories '(s03-configured-source-edge s03-settings-cut-defined-p car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-saved-settings-word-follows-the-byte-received-for-the-reference-payload
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (old (s03-pending-settings-word prior))
       (bytes (s03-reference-settings-payload-bytes-at-edge partial (nth 6 (s14-rx-decode receiver)))))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-physical-packet-header-state-p pre partial wait length core-busy sampler-busy done winner))
      (equal (s03-pending-settings-word next) (s03-seed-payload-capture bytes old))))
  :hints (("Goal"
           :use (s03-the-typed-physical-parser-clock-updates-the-saved-settings-word-by-its-measured-capture
                 stories260k-fit03-the-physical-settings-capture-selects-the-reference-payload-byte-from-the-actual-receiver)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
