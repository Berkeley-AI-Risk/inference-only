(in-package "SV")
(include-book "source-transmit-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-defined-transmitter-state-p (saved)
  (b* (((list (list sending idx kind lo hi crc) (list ctr bit shift busy)) saved))
    (and (equal saved (list (list sending idx kind lo hi crc) (list ctr bit shift busy)))
         (bitp sending) (unsigned-byte-p 3 idx) (unsigned-byte-p 8 kind)
         (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
         (unsigned-byte-p 8 ctr) (unsigned-byte-p 4 bit) (unsigned-byte-p 10 shift) (bitp busy))))

(fgl::def-fgl-thm s03-the-defined-local-transmitter-step-matches-the-certified-uart-step
  (implies (and (bitp sending) (unsigned-byte-p 3 idx) (unsigned-byte-p 8 saved-kind)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 ctr) (unsigned-byte-p 4 bit) (unsigned-byte-p 10 shift) (bitp busy)
                (bitp rst) (bitp respond) (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token))
    (let ((saved (list (list sending idx saved-kind lo hi crc) (list ctr bit shift busy))))
      (equal (s03-transmit-local-edge saved (list rst respond kind token))
             (s14-transmit-step saved rst respond kind token))))
  :rule-classes nil)

(fgl::def-fgl-thm s03-a-running-transmitter-ignores-the-unselected-response-data
  (implies (and (bitp sending) (unsigned-byte-p 3 idx) (unsigned-byte-p 8 saved-kind)
                (unsigned-byte-p 8 lo) (unsigned-byte-p 8 hi) (unsigned-byte-p 8 crc)
                (unsigned-byte-p 8 ctr) (unsigned-byte-p 4 bit) (unsigned-byte-p 10 shift) (bitp busy)
                (unsigned-byte-p 8 kind-upper) (unsigned-byte-p 8 kind-lower)
                (unsigned-byte-p 9 token-upper) (unsigned-byte-p 9 token-lower))
    (let ((saved (list (list sending idx saved-kind lo hi crc) (list ctr bit shift busy))))
      (equal (s03-transmit-local-edge
              saved (list 1 0 (4vec kind-upper kind-lower) (4vec token-upper token-lower)))
             (s14-transmit-step saved 1 0 0 0))))
  :rule-classes nil)

(local (defthmd s03-a-defined-transmitter-tuple-refines-the-shared-primitive
  (implies (and (s03-defined-transmitter-state-p saved) (bitp rst) (bitp respond)
                (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token))
    (equal (s03-transmit-local-edge saved (list rst respond kind token))
           (s14-transmit-step saved rst respond kind token)))
  :hints (("Goal"
           :use ((:instance s03-the-defined-local-transmitter-step-matches-the-certified-uart-step
                            (sending (car (car saved))) (idx (cadr (car saved)))
                            (saved-kind (caddr (car saved))) (lo (cadddr (car saved)))
                            (hi (car (cddddr (car saved)))) (crc (cadr (cddddr (car saved))))
                            (ctr (car (cadr saved))) (bit (cadr (cadr saved)))
                            (shift (caddr (cadr saved))) (busy (cadddr (cadr saved)))))
           :in-theory (union-theories '(s03-defined-transmitter-state-p car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-transmit-command-is-a-complete-four-item-readback
  (let ((command (s03-transmit-command pre)))
    (equal command (list (car command) (cadr command) (caddr command) (cadddr command))))
  :hints (("Goal" :in-theory (enable s03-transmit-command s03-measured-paths)))))

(defthm stories260k-fit03-a-released-source-transmit-clock-refines-the-shared-uart-step-on-defined-ports
  (let* ((env (s03-source-edge-environment prior pins common))
         (edge (s03-work-edge env)) (next (mv-nth 0 edge))
         (cmd (s03-transmit-command (mv-nth 1 edge)))
         (saved (s03-saved-transmitter prior)))
    (implies (and (equal (car pins) 1) (s03-defined-transmitter-state-p saved)
                  (bitp (car cmd)) (bitp (cadr cmd)) (unsigned-byte-p 8 (caddr cmd))
                  (unsigned-byte-p 9 (cadddr cmd)))
      (equal (s03-saved-transmitter next)
             (s14-transmit-step saved (car cmd) (cadr cmd) (caddr cmd) (cadddr cmd)))))
  :hints (("Goal"
           :use (stories260k-fit03-actual-serializer-and-uart-registers-follow-each-measured-response-clock
                 (:instance s03-the-measured-transmit-command-is-a-complete-four-item-readback
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-defined-transmitter-tuple-refines-the-shared-primitive
                            (saved (s03-saved-transmitter prior))
                            (rst (car (s03-transmit-command (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (respond (cadr (s03-transmit-command (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (kind (caddr (s03-transmit-command (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (token (cadddr (s03-transmit-command (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defthm stories260k-fit03-released-transmitter-wire-is-the-certified-uart-state-decode
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-source-edge env))))
    (implies (equal (car pins) 1)
      (equal (s03-measured-paths '("tx_ready" "uart_tx") pre)
             (s14-tx-outputs (cadr (s03-saved-transmitter prior))))))
  :hints (("Goal"
           :use (s03-released-source-transmitter-projections-carry-across-the-edge
                 (:instance s03-measured-transmitter-wire-and-ready-are-the-local-output-decode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("tx_ready" "uart_tx")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p)) (theory 'minimal-theory))))
  :rule-classes nil)

(defund s03-quiet-transmit-command-p (cmd)
  (and (equal (car cmd) 1) (equal (cadr cmd) 0)
       (unsigned-byte-p 8 (4vec->upper (caddr cmd)))
       (unsigned-byte-p 8 (4vec->lower (caddr cmd)))
       (unsigned-byte-p 9 (4vec->upper (cadddr cmd)))
       (unsigned-byte-p 9 (4vec->lower (cadddr cmd)))
       (4vec-p (caddr cmd)) (4vec-p (cadddr cmd))
       (equal cmd (list 1 0 (caddr cmd) (cadddr cmd)))))

(local (defthmd s03-the-local-quiet-transmitter-carries-on-with-unselected-response-data
  (implies (and (s03-defined-transmitter-state-p saved) (s03-quiet-transmit-command-p cmd))
    (equal (s03-transmit-local-edge saved cmd) (s14-transmit-step saved 1 0 0 0)))
  :hints (("Goal"
           :use ((:instance s03-a-running-transmitter-ignores-the-unselected-response-data
                            (sending (car (car saved))) (idx (cadr (car saved)))
                            (saved-kind (caddr (car saved))) (lo (cadddr (car saved)))
                            (hi (car (cddddr (car saved)))) (crc (cadr (cddddr (car saved))))
                            (ctr (car (cadr saved))) (bit (cadr (cadr saved)))
                            (shift (caddr (cadr saved))) (busy (cadddr (cadr saved)))
                            (kind-upper (4vec->upper (caddr cmd))) (kind-lower (4vec->lower (caddr cmd)))
                            (token-upper (4vec->upper (cadddr cmd))) (token-lower (4vec->lower (cadddr cmd))))
                 (:instance 4vec-elim (x (caddr cmd))) (:instance 4vec-elim (x (cadddr cmd))))
           :in-theory (union-theories '(s03-defined-transmitter-state-p s03-quiet-transmit-command-p car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-source-transmitter-continues-the-shared-frame-without-a-new-response
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (saved (s03-saved-transmitter prior))
       (cmd (s03-transmit-command pre)))
    (implies (and (equal (car pins) 1) (s03-defined-transmitter-state-p saved) (s03-quiet-transmit-command-p cmd))
      (equal (s03-saved-transmitter next) (s14-transmit-step saved 1 0 0 0))))
  :hints (("Goal"
           :use (stories260k-fit03-actual-serializer-and-uart-registers-follow-each-measured-response-clock
                 (:instance s03-the-local-quiet-transmitter-carries-on-with-unselected-response-data
                            (saved (s03-saved-transmitter prior))
                            (cmd (s03-transmit-command
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
