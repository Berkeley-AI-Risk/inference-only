(in-package "SV")
(include-book "source-transmit-reference-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-transmit-command-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-reference-commands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-packet-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-packet-observer-and-transmit-readback-share-reply-signals
  (let* ((actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre)))
         (cmd (s03-transmit-command pre)))
    (and (equal (nth 5 actions) (cadr cmd))
         (implies (equal (cadr cmd) 1)
           (and (equal (nth 6 actions) (cadddr cmd))
                (equal (nth 7 actions) (caddr cmd))))))
  :hints (("Goal"
           :in-theory (e/d (s03-packet-observable-effects s03-transmit-command s03-measured-paths
                            nth take car-cons cdr-cons)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-measured-reply-command-is-the-complete-four-wire-vector
  (equal (s03-transmit-command pre)
         (list (s260-pin "rst_n" pre) (cadr (s03-transmit-command pre))
               (caddr (s03-transmit-command pre)) (cadddr (s03-transmit-command pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-transmit-command s260-pin s03-measured-paths car-cons cdr-cons)
                           (svex-env-lookup))))))

(local (defthmd s03-the-packet-reply-chooses-the-same-frame-as-the-shared-transmitter
  (implies (and (equal cmd (list 1 (nth 5 actions) kind token))
                (bitp (nth 5 actions))
                (implies (equal (nth 5 actions) 1)
                  (and (equal kind (nth 7 actions)) (equal token (nth 6 actions))
                       (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token))))
    (equal (s14-uart-reference-edge nil (s03-reference-transmit-word cmd))
           (if (equal (nth 5 actions) 1) (list (acl2::tp-frame #x5a (nth 7 actions) (nth 6 actions)) 0)
             nil)))
  :hints (("Goal"
           :in-theory (e/d (s14-uart-reference-edge s03-reference-transmit-word logbit bitp)
                           (acl2::tp-frame logapp logtail loghead unsigned-byte-p))
           :do-not-induct t))))

(defthmd s03-the-released-packet-reply-drives-the-reference-next-bit-and-transmitter-state
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cmd (s03-transmit-command pre))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor (s03-reference-transmit-word cmd)))
       (actions (s03-packet-observable-effects (s03-measured-paths *s03-packet-output-paths* pre)))
       (respond (nth 5 actions))
       (token (nth 6 actions)) (kind (nth 7 actions))
       (tx-next (if (equal respond 1) (list (acl2::tp-frame #x5a kind token) 0) nil)))
    (implies (and (equal (car pins) 1)
                  (equal (s260-pin "rst_n" pre) 1)
                  (s03-saved-transmit-state-matches-reference-p prior cursor nil)
                  (bitp respond)
                  (implies (equal respond 1)
                    (and (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token))))
      (and (s03-saved-transmit-state-matches-reference-p next after tx-next)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx-next)))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-released-reply-clock-refines-the-reference-transmitter (tx nil))
                 (:instance s03-a-released-physical-clock-with-respond-low-has-a-valid-quiet-transmit-command
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-packet-observer-and-transmit-readback-share-reply-signals
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-measured-reply-command-is-the-complete-four-wire-vector
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-packet-reply-chooses-the-same-frame-as-the-shared-transmitter
                            (cmd (s03-transmit-command
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (actions (s03-packet-observable-effects
                                       (s03-measured-paths *s03-packet-output-paths*
                                         (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (kind (caddr (s03-transmit-command
                                           (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                            (token (cadddr (s03-transmit-command
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-reference-transmit-command-p bitp
                                        car-cons cdr-cons (:e equal) (:e null))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
