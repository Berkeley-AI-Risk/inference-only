(in-package "SV")
(include-book "source-pre-head-cache-observer-read-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-observer-read-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-invariant-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-signed-cache-word-and-its-physical-plane-agree-on-the-bit
  (implies (and (unsigned-byte-p 4 bit) (signed-byte-p 16 value))
    (and (bitp (acl2::logbit bit value))
         (equal (4vec-part-select bit 1 value) (acl2::logbit bit value))))
  :rule-classes nil))

(local (defthmd s03-a-defined-bit-is-the-decoded-read-word-of-its-physical-plane
  (implies (and (bitp value) (equal (4vec-part-select 0 1 raw) value))
    (equal (s260-pin-word raw 1 nil) value))
  :hints (("Goal"
           :in-theory (union-theories '(s260-pin-word bitp (:e equal) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-addressed-cache-plane-is-named-by-its-bank-half-and-bit
  (implies (equal half (acl2::logbit 14 address))
    (equal (s03-cache-flat-addressed-plane bank address bit)
           (s03-cache-indexed-plane bank half bit)))
  :hints (("Goal" :in-theory (enable s03-cache-flat-addressed-plane)))))

(defthmd s03-a-selected-post-cache-data-bit-is-the-old-reference-ram-bit
  (b* ((bank (car key))
       (address (s14-flat-address key))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (value (acl2::tp-read key ram nil nil))
       (physical (append (s260-plane-path unit half bit) "DO"))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (member-equal bank '(:kc :vc))
                  (unsigned-byte-p 15 address) (bitp half) (unsigned-byte-p 4 bit)
                  (equal half (acl2::logbit 14 address)) (equal re 1) (equal ra address)
                  (bitp we) (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (s03-cache-bit-matches-reference-ram-p key bit prior ram) (signed-byte-p 16 value))
      (equal (s260-pin-word (s260-pin physical observed-post) 1 nil)
             (acl2::logbit bit value))))
  :hints (("Goal"
           :use ((:instance s03-a-binary-half-and-defined-bit-name-a-released-cache-plane
                            (bank (car key)))
                 (:instance s03-the-addressed-cache-plane-is-named-by-its-bank-half-and-bit
                            (bank (car key)) (address (s14-flat-address key)))
                 (:instance s03-each-measured-cache-data-output-is-the-new-saved-plane-register
                            (prefix (s03-cache-indexed-plane (car key) half bit)))
                 (:instance stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit
                            (address (s14-flat-address key)) (bank (car key)))
                 (:instance s03-the-signed-cache-word-and-its-physical-plane-agree-on-the-bit
                            (value (acl2::tp-read key ram nil nil))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-cache-indexed-plane s03-cache-bit-matches-reference-ram-p
                                          s03-a-defined-bit-is-the-decoded-read-word-of-its-physical-plane
                                          (:e equal) (:e bitp) car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-selected-post-cache-data-vector-reads-the-initialized-reference-word
  (b* ((bank (car key))
       (address (s14-flat-address key))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (value (acl2::tp-read key ram nil nil))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (member-equal bank '(:kc :vc))
                  (unsigned-byte-p 15 address) (bitp half) (equal half (acl2::logbit 14 address))
                  (equal re 1) (equal ra address) (bitp we) (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (s03-cache-ready-key-p key cursor) (s03-initialized-cache-matches-reference-p cursor prior ram)
                  (signed-byte-p 16 value))
      (equal (s260-bit-plane-word (s260-port-values (s260-bank-plane-ports 16 unit half '("DO")) observed-post))
             (loghead 16 value))))
  :hints (("Goal"
           :use ((:instance s03-the-ordered-cache-data-contacts-decode-the-reference-low-word
                            (count 16) (unit (if (eq (car key) :kc) "kc_mem_bank" "vc_mem_bank"))
                            (word (acl2::tp-read key ram nil nil))
                            (sample (mv-nth 1 (s03-core-effect-probe-pair
                                      (s03-source-edge-environment prior pins (s260-source-configuration))
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
                                      (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))))
                 (:instance s03-a-selected-post-cache-data-bit-is-the-old-reference-ram-bit
                            (bit (s03-cache-observer-read-bits-match-p-witness
                                  16 (if (eq (car key) :kc) "kc_mem_bank" "vc_mem_bank") half
                                  (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pins (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                                  (acl2::tp-read key ram nil nil))))
                 (:instance s03-initialized-cache-matches-reference-p-necc (saved prior)
                            (bit (s03-cache-observer-read-bits-match-p-witness
                                  16 (if (eq (car key) :kc) "kc_mem_bank" "vc_mem_bank") half
                                  (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pins (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                                  (acl2::tp-read key ram nil nil)))))
           :in-theory (union-theories '(s03-cache-observer-read-bits-match-p
                                        unsigned-byte-p integer-range-p natp
                                        (:e expt) (:e equal) (:e member-equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
