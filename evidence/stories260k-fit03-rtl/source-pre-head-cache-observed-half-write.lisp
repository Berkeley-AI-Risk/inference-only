(in-package "SV")
(include-book "source-pre-head-cache-observer-write-vectors"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-sixteen-observed-result-planes-are-the-low-bits-of-the-signed-value
  (implies (signed-byte-p 16 value)
    (equal (s03-cache-result-plane-words 16 (loghead 64 value))
           (s03-observed-cache-write-bits 16 value)))
  :rule-classes nil))

(defthmd s03-the-observed-physical-cache-half-reports-its-exact-source-address-and-signed-value
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (result (s03-head-contact "result" pre))
       (enable (s03-cache-plane-half-enabled we wa half)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (bitp re) (bitp we)
                  (implies (equal re 1) (unsigned-byte-p 15 ra))
                  (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (implies (equal enable 1)
                    (and (signed-byte-p 16 value) (equal result (loghead 64 value)))))
      (equal (s260-kv-half-row bank unit half t observed-pre observed-post)
             (if (equal enable 1) (list (list bank (s260-address-from-pins bank wa) value)) nil))))
  :hints (("Goal"
           :use ((:instance s03-the-cache-half-observer-reads-the-fitted-write-enable-address-and-ordered-bit-vectors
                            (count 16))
                 (:instance s03-the-split-cache-enable-is-defined-whenever-its-logical-address-is-defined
                            (enable (caddr (s03-pre-head-cache-controls bank
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (address (cadddr (s03-pre-head-cache-controls bank
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))))
                 s03-the-sixteen-observed-result-planes-are-the-low-bits-of-the-signed-value
                 (:instance s03-an-observed-cache-half-write-decodes-the-full-address-and-signed-word
                            (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
                            (enable (caddr (s03-pre-head-cache-controls bank
                                      (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (address (cadddr (s03-pre-head-cache-controls bank
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (word value)
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pins (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pins (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-cache-plane-half-enabled (:e natp) (:e bitp) (:e <) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
