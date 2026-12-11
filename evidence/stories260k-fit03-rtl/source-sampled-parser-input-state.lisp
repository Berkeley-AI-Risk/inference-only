(in-package "SV")
(include-book "source-sampled-parser-saved-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-transmit-mode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-parser-bus-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-command-seed-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-eight-parser-and-tape-projection-words-are-the-named-pins
  (let ((words (s03-measured-paths *s03-parser-and-counter-paths* pre)))
    (and (equal (nth 0 words) (s260-pin "rx_index" pre))
         (equal (nth 1 words) (s260-pin "opcode" pre))
         (equal (nth 2 words) (s260-pin "low_byte" pre))
         (equal (nth 3 words) (s260-pin "high_byte" pre))
         (equal (nth 4 words) (s260-pin "checksum" pre))
         (equal (nth 5 words) (s260-pin "wait_clocks" pre))
         (equal (nth 6 words) (s260-pin "length" pre))
         (equal (nth 7 words) (s260-pin "cached" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-pairs-of-known-parser-probes-project-individually
  (implies (equal (s03-measured-paths (list a b) pre) (s03-measured-paths (list a b) expanded))
    (and (equal (s260-pin a pre) (s260-pin a expanded))
         (equal (s260-pin b pre) (s260-pin b expanded))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        car-cons cdr-cons (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-parser-rx-pair-is-the-actual-byte-and-valid-pin
  (equal (s03-measured-paths '("rx_valid" "rx_byte") pre)
         (list (s260-pin "rx_valid" pre) (s260-pin "rx_byte" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-parser-clock-has-defined-inputs-from-related-saved-packet-and-serializer-state
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common))
       (saved (s03-saved-parser-and-counters prior)))
    (implies (and (equal (car pins) 1)
                  (s03-saved-parser-fields-defined-p prior)
                  (s14-rxp (s03-receiver-state prior))
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (implies tx (equal (nth 0 saved) 0))
                  (unsigned-byte-p 8 (nth 6 saved)) (unsigned-byte-p 8 (nth 7 saved))
                  (bitp (s260-pin "core_busy" pre))
                  (bitp (s260-pin "sample_busy" pre))
                  (bitp (s260-pin "done" pre)))
      (s03-parser-inputs-defined-at-clock-p pre)))
  :hints (("Goal"
           :use (s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
                 s03-the-work-clock-measures-the-binary-reset-input
                 stories260k-fit03-the-physical-parser-receives-the-byte-from-the-reference-equivalent-uart-state
                 stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 (:instance s03-the-measured-parser-winner-and-pending-seed-ports-have-their-declared-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-eight-parser-and-tape-projection-words-are-the-named-pins
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance s03-the-parser-rx-pair-is-the-actual-byte-and-valid-pin
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("winner" "pending_seed")) (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("rst_n" "rst_n")) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-pairs-of-known-parser-probes-project-individually
                            (a "winner") (b "pending_seed")
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (expanded (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-pairs-of-known-parser-probes-project-individually
                            (a "rst_n") (b "rst_n")
                            (pre (mv-nth 1 (s03-configured-source-edge prior pins common)))
                            (expanded (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-configured-source-edge s03-parser-inputs-defined-at-clock-p
                                        s03-saved-parser-fields-defined-p car-cons cdr-cons cons-equal
                                        (:e bitp) (:e s03-known-measured-paths-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
