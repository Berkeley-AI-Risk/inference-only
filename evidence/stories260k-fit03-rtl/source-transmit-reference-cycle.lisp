(in-package "SV")
(include-book "source-transmit-post-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-transmit-reset"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tx-history/tx-history" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-saved-transmit-state-matches-reference-p (prior cursor tx)
  (and (s14-ghost-agrees (s03-saved-transmitter prior) cursor)
       (equal (s14-ghost-view cursor) tx)))

; An unused reply payload can have unequal four-state rails. Require
; defined kind/token values only when the controller actually starts a reply.
(defund s03-reference-transmit-command-p (cmd tx)
  (or (s03-quiet-transmit-command-p cmd)
      (and (null tx) (unsigned-byte-p 8 (caddr cmd)) (unsigned-byte-p 9 (cadddr cmd))
           (equal cmd (list 1 1 (caddr cmd) (cadddr cmd))))))

(defund s03-reference-transmit-word (cmd)
  (if (equal (cadr cmd) 1)
      (logapp 2 3 (logapp 8 (caddr cmd) (loghead 9 (cadddr cmd))))
    1))

(local (fgl::def-fgl-thm s03-frame-cursor-has-defined-serializer-and-transmitter-words
  (implies (s14-phase-valid kind tok k bit elapsed stale)
    (s03-defined-transmitter-state-p (s14-frame-state kind tok k bit elapsed stale)))
  :rule-classes nil))

(local (defthmd s03-reference-transmitter-ghost-always-has-defined-saved-words
  (implies (s14-ghost-agrees saved cursor)
    (s03-defined-transmitter-state-p saved))
  :hints (("Goal"
           :cases (cursor)
           :use ((:instance s03-frame-cursor-has-defined-serializer-and-transmitter-words
                            (kind (car cursor)) (tok (cadr cursor)) (k (caddr cursor))
                            (bit (cadddr cursor)) (elapsed (nth 4 cursor)) (stale (nth 5 cursor))))
           :in-theory (union-theories '(s14-ghost-agrees s14-ghost-valid s14-idle-transmitterp
                                        s14-ghost-frame s03-defined-transmitter-state-p
                                        car-cons cdr-cons cons-equal (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-no-reference-transmit-frame-means-that-the-physical-serializer-is-idle
  (implies (and (s14-ghost-agrees saved cursor) (equal (s14-ghost-view cursor) nil))
    (equal (caar saved) 0))
  :hints (("Goal"
           :cases (cursor)
           :in-theory (union-theories '(s14-ghost-agrees s14-ghost-valid s14-ghost-view s14-ref-phase
                                        s14-idle-transmitterp car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-packed-reply-decodes-to-the-same-defined-response-fields
  (implies (and (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token))
    (equal (s14-uart-edge saved (s03-reference-transmit-word (list 1 1 kind token)))
           (s14-transmit-step saved 1 (if (eql (caar saved) 0) 1 0) kind token)))
  :hints (("Goal"
           :in-theory (e/d (s14-uart-edge s03-reference-transmit-word logbit)
                           (s14-transmit-step logapp logtail loghead unsigned-byte-p))
           :do-not-induct t))))

(local (defthmd s03-a-quiet-released-packed-command-advances-the-transmitter-without-a-reply
  (equal (s14-uart-edge saved 1) (s14-transmit-step saved 1 0 0 0))
  :hints (("Goal"
           :in-theory (union-theories '(s14-uart-edge (:e logcar) (:e logbit) (:e loghead)
                                        (:e logtail) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-live-measured-response-selects-the-shared-uart-step
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cmd (s03-transmit-command pre)) (saved (s03-saved-transmitter prior)))
    (implies (and (equal (car pins) 1)
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s03-reference-transmit-command-p cmd tx))
      (equal (s03-saved-transmitter next)
             (s14-uart-edge saved (s03-reference-transmit-word cmd)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-source-transmitter-continues-the-shared-frame-without-a-new-response
                 stories260k-fit03-a-released-source-transmit-clock-refines-the-shared-uart-step-on-defined-ports
                 (:instance s03-packed-reply-decodes-to-the-same-defined-response-fields
                            (saved (s03-saved-transmitter prior))
                            (kind (caddr (s03-transmit-command (mv-nth 1 (s03-work-edge
                                      (s03-source-edge-environment prior pins common))))))
                            (token (cadddr (s03-transmit-command (mv-nth 1 (s03-work-edge
                                      (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-saved-transmit-state-matches-reference-p s03-reference-transmit-command-p
                                        s03-reference-transmit-word s03-quiet-transmit-command-p
                                        s03-reference-transmitter-ghost-always-has-defined-saved-words
                                        s03-no-reference-transmit-frame-means-that-the-physical-serializer-is-idle
                                        s03-a-quiet-released-packed-command-advances-the-transmitter-without-a-reply
                                        car-cons cdr-cons (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-measured-released-reply-clock-refines-the-reference-transmitter
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cmd (s03-transmit-command pre))
       (word (s03-reference-transmit-word cmd))
       (after (s14-uart-ghost-next (s03-saved-transmitter prior) cursor word))
       (tx-next (s14-uart-reference-edge tx word)))
    (implies (and (equal (car pins) 1)
                  (s03-saved-transmit-state-matches-reference-p prior cursor tx)
                  (s03-reference-transmit-command-p cmd tx))
      (and (s03-saved-transmit-state-matches-reference-p next after tx-next)
           (equal (s260-pin "uart_tx" post) (acl2::tp-tx-pin tx-next)))))
  :hints (("Goal"
           :use (s03-the-live-measured-response-selects-the-shared-uart-step
                 s03-the-physical-post-edge-uart-tx-pin-reads-the-next-saved-transmitter
                 (:instance s14-any-uart-edge-with-reset
                            (s (s03-saved-transmitter prior)) (g cursor)
                            (word (s03-reference-transmit-word
                                    (s03-transmit-command (mv-nth 1 (s03-work-edge
                                      (s03-source-edge-environment prior pins common))))))))
           :in-theory (union-theories '(s03-saved-transmit-state-matches-reference-p
                                        s14-uart-local-result s03-reference-transmit-word
                                        (:type-prescription logapp) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-sampled-reset-establishes-the-reference-idle-transmit-state
  (b* (((mv next & &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (equal (car pins) 0)
      (s03-saved-transmit-state-matches-reference-p next nil nil)))
  :hints (("Goal"
           :use stories260k-fit03-the-sampled-reset-establishes-the-entire-saved-transmitter-idle-state
           :in-theory (union-theories '(s03-saved-transmit-state-matches-reference-p
                                        (:e s14-ghost-agrees) (:e s14-ghost-view) (:e equal))
                                      (theory 'minimal-theory)))))
