(in-package "SV")
(include-book "source-transmit-reference-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-matched-serializer-saved-sending-bit-is-the-reference-transmit-mode
  (implies (s03-saved-transmit-state-matches-reference-p prior cursor tx)
    (equal (caar (s03-saved-transmitter prior)) (if tx 1 0)))
  :hints (("Goal"
           :cases (cursor)
           :in-theory (union-theories '(s03-saved-transmit-state-matches-reference-p
                                        s14-ghost-agrees s14-ghost-valid s14-ghost-view s14-ghost-frame
                                        s14-idle-transmitterp s14-ref-phase s14-frame-state
                                        car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-serializer-readback-begins-with-the-measured-sending-contact
  (equal (caar (s03-transmitter-readback pre)) (s260-pin "sending" pre))
  :hints (("Goal"
           :in-theory (union-theories '(s03-transmitter-readback s03-measured-paths s260-pin
                                        car-cons cdr-cons (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-released-physical-parser-sending-pin-is-the-reference-transmit-mode
  (let ((pre (mv-nth 1 (s03-configured-source-edge prior pins common))))
    (implies (and (equal (car pins) 1) (s03-saved-transmit-state-matches-reference-p prior cursor tx))
      (equal (s260-pin "sending" pre) (if tx 1 0))))
  :hints (("Goal"
           :use (s03-the-matched-serializer-saved-sending-bit-is-the-reference-transmit-mode
                 s03-released-source-transmitter-projections-carry-across-the-edge
                 (:instance s03-the-serializer-readback-begins-with-the-measured-sending-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("sending")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths s260-pin cons-equal
                                        (:e s03-known-measured-paths-p) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
