(in-package "SV")
(include-book "source-transmit-reference"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "frame-history/frame-history" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-valid-transmit-frame-cursor-p (k bit elapsed)
  (and (unsigned-byte-p 3 k) (< k 5) (unsigned-byte-p 4 bit) (<= bit 10)
       (unsigned-byte-p 8 elapsed) (< elapsed 234)
       (implies (equal bit 10) (equal elapsed 0))))

(local (fgl::def-fgl-thm s03-saved-frame-cursor-instantiates-defined-physical-transmitter-words
  (implies (and (unsigned-byte-p 8 kind) (unsigned-byte-p 9 tok) (unsigned-byte-p 8 stale-crc)
                (s03-valid-transmit-frame-cursor-p k bit elapsed))
    (s03-defined-transmitter-state-p (s14-frame-state kind tok k bit elapsed stale-crc)))
  :rule-classes nil))

(defthm stories260k-fit03-the-released-source-uart-drives-the-reference-reply-bit-at-every-frame-position
  (b* (((mv & pre &) (s03-configured-source-edge prior pins common)))
    (implies (and (equal (car pins) 1)
                  (unsigned-byte-p 8 kind) (unsigned-byte-p 9 tok) (unsigned-byte-p 8 stale-crc)
                  (s03-valid-transmit-frame-cursor-p k bit elapsed)
                  (equal (s03-saved-transmitter prior) (s14-frame-state kind tok k bit elapsed stale-crc)))
      (equal (cadr (s03-measured-paths '("tx_ready" "uart_tx") pre))
             (acl2::tp-tx-pin (list (nthcdr k (s14-tx-frame kind tok)) (+ (* 234 bit) elapsed))))))
  :hints (("Goal"
           :use (stories260k-fit03-released-transmitter-wire-is-the-certified-uart-state-decode
                 s14-pin-for-every-frame-position)
           :in-theory (union-theories '(s03-configured-source-edge s03-valid-transmit-frame-cursor-p s14-wire-level)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-measured-sampled-reply-request-starts-the-reference-five-byte-frame
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (saved (s03-saved-transmitter prior))
       (sending (caar saved))
       (crc (cadr (cddddr (car saved))))
       (busy (cadddr (cadr saved))))
    (implies (and (equal (car pins) 1) (s03-defined-transmitter-state-p saved)
                  (equal sending 0) (equal busy 0) (unsigned-byte-p 9 token)
                  (equal (s03-transmit-command pre) (list 1 1 #x81 token)))
      (equal (s03-saved-transmitter next) (s14-frame-state #x81 token 0 0 0 crc))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-source-transmit-clock-refines-the-shared-uart-step-on-defined-ports
                 (:instance s14-magic-starts-frame
                            (kind #x81) (tok token)
                            (idx (cadr (car (s03-saved-transmitter prior))))
                            (old-kind (caddr (car (s03-saved-transmitter prior))))
                            (old-low (cadddr (car (s03-saved-transmitter prior))))
                            (old-high (car (cddddr (car (s03-saved-transmitter prior)))))
                            (crc (cadr (cddddr (car (s03-saved-transmitter prior)))))
                            (ctr (car (cadr (s03-saved-transmitter prior))))
                            (bit (cadr (cadr (s03-saved-transmitter prior))))
                            (shift (caddr (cadr (s03-saved-transmitter prior))))))
           :in-theory (union-theories '(s03-defined-transmitter-state-p car-cons cdr-cons
                                        (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-source-frame-without-another-response-advances-by-one-uart-clock
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (after (s03-saved-transmitter next)))
    (implies (and (equal (car pins) 1) (s03-quiet-transmit-command-p (s03-transmit-command pre))
                  (unsigned-byte-p 8 kind) (unsigned-byte-p 9 tok) (unsigned-byte-p 8 stale-crc)
                  (s03-valid-transmit-frame-cursor-p k bit elapsed)
                  (equal (s03-saved-transmitter prior) (s14-frame-state kind tok k bit elapsed stale-crc)))
      (cond ((and (< bit 10) (< elapsed 233))
             (equal after (s14-frame-state kind tok k bit (1+ elapsed) stale-crc)))
            ((< bit 10)
             (equal after (s14-frame-state kind tok k (1+ bit) 0 stale-crc)))
            ((< k 4)
             (equal after (s14-frame-state kind tok (1+ k) 0 0 stale-crc)))
            (t (and (equal (car (car after)) 0) (equal (s14-tx-outputs (cadr after)) '(1 1)))))))
  :hints (("Goal"
           :use (s03-saved-frame-cursor-instantiates-defined-physical-transmitter-words
                 stories260k-fit03-the-released-source-transmitter-continues-the-shared-frame-without-a-new-response
                 s14-five-byte-transmission-step)
           :in-theory (union-theories '(s03-valid-transmit-frame-cursor-p)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
