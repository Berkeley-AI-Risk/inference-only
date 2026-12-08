(in-package "SV")

(include-book "source-transmit-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tx-history/tx-history" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Reset discards even an unfinished reply. On released clocks the decoder can
; request a new frame only after the preceding frame has left the wire.
(defund s260-response-word (row)
  (logapp 1 (car row) (logapp 1 (cadr row) (logapp 8 (caddr row) (loghead 9 (cadddr row))))))
(defund s260-admissible-response-p (row tx)
  (or (eql (car row) 0)
      (and (eql (car row) 1) (bitp (cadr row))
           (unsigned-byte-p 8 (caddr row)) (unsigned-byte-p 9 (cadddr row))
           (implies tx (eql (cadr row) 0)))))
(defund s260-reference-response (tx row)
  (cond ((eql (car row) 0) nil) (tx (acl2::tp-tx-advance tx))
        ((eql (cadr row) 1) (list (acl2::tp-frame 90 (caddr row) (cadddr row)) 0))
        (t nil)))
(defun s260-admissible-responses-p (rows tx)
  (if (endp rows) t (and (s260-admissible-response-p (car rows) tx)
                         (s260-admissible-responses-p (cdr rows) (s260-reference-response tx (car rows))))))
(defun s260-v2-response-line (rows tx)
  (if (endp rows) nil
    (let ((after (s260-reference-response tx (car rows))))
      (cons (acl2::tp-tx-pin after) (s260-v2-response-line (cdr rows) after)))))
(defthmd s260-response-field-unpack
  (implies (and (s260-admissible-response-p row tx) (not (equal (car row) 0)))
    (let ((word (s260-response-word row)))
      (and (equal (logcar word) 1) (equal (logbit 1 word) (cadr row))
           (equal (loghead 8 (logtail 2 word)) (caddr row))
           (equal (loghead 9 (logtail 10 word)) (cadddr row)))))
  :hints (("Goal" :in-theory (enable s260-response-word s260-admissible-response-p logbit bitp))))
(defthmd s260-reference-busy-iff-sending
  (implies (s14-ghost-agrees s g)
    (and (implies (s14-ghost-view g) (equal (caar s) 1))
         (implies (not (s14-ghost-view g)) (equal (caar s) 0))))
  :hints (("Goal" :cases ((consp g) g)
           :in-theory (union-theories '(s14-ghost-agrees s14-ghost-frame s14-frame-state s14-ghost-valid s14-idle-transmitterp
              s14-ghost-view s14-ref-phase car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-sending-and-permit
  (implies (and (s14-ghost-agrees s g) (s260-admissible-response-p row (s14-ghost-view g)) (equal (car row) 1))
           (equal (if (eql (caar s) 0) (cadr row) 0) (cadr row)))
  :hints (("Goal" :use (s260-reference-busy-iff-sending) :cases ((s14-ghost-view g))
           :in-theory (union-theories (quote (s260-admissible-response-p eql)) (theory (quote minimal-theory))))))
(defthmd s260-transmit-on-released-response
  (implies (and (not (equal (car row) 0)) (s14-ghost-agrees s g) (s260-admissible-response-p row (s14-ghost-view g)))
    (b* ((w (s260-response-word row)))
      (and (equal (s260-tx-response-step s row) (s14-uart-edge s w))
           (equal (s260-reference-response (s14-ghost-view g) row) (s14-uart-reference-edge (s14-ghost-view g) w)))))
  :hints (("Goal" :use ((:instance s260-response-field-unpack (tx (s14-ghost-view g))) s260-sending-and-permit)
           :in-theory (union-theories '(s260-admissible-response-p s260-reference-response s14-uart-edge s14-uart-reference-edge
                         s260-tx-response-step (:e eql)) (theory 'minimal-theory)))))
(defund s260-next-reply-ghost (s g row)
  (if (equal (car row) 0) nil (s14-uart-ghost-next s g (s260-response-word row))))
(defthmd s260-v2-response-advance
  (implies (and (s14-ghost-agrees s g) (s260-admissible-response-p row (s14-ghost-view g)))
    (b* ((next (s260-tx-response-step s row)) (ghost (s260-next-reply-ghost s g row)))
      (and (s14-ghost-agrees next ghost) (equal (s14-ghost-view ghost) (s260-reference-response (s14-ghost-view g) row))
           (equal (s14-wire-level next) (acl2::tp-tx-pin (s14-ghost-view ghost))))))
  :hints (("Goal" :cases ((equal (car row) 0))
           :use (s260-transmit-on-released-response (:instance s14-any-uart-edge-with-reset (word (s260-response-word row))))
           :in-theory (union-theories '(s14-uart-local-result (:type-prescription s260-response-word) s260-next-reply-ghost
                      (:e s14-ghost-view) (:e s14-ghost-agrees) (:e s260-after-tx-reset) (:e s14-wire-level) (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory)))
          ("Subgoal 1" :in-theory (union-theories '(s260-tx-response-step s260-reference-response s260-next-reply-ghost
                       (:e s14-ghost-view) (:e s14-ghost-agrees) (:e s260-after-tx-reset) (:e s14-wire-level) (:e acl2::tp-tx-pin))
                                       (theory 'minimal-theory)))))
(defun s260-reply-induct (s g rows)
  (if (endp rows) (list s g)
    (s260-reply-induct (s260-tx-response-step s (car rows)) (s260-next-reply-ghost s g (car rows)) (cdr rows))))
(defthmd s260-v2-on-admissible-responses
  (implies (and (s14-ghost-agrees s g) (s260-admissible-responses-p rows (s14-ghost-view g)))
    (equal (s260-response-line s rows) (s260-v2-response-line rows (s14-ghost-view g))))
  :hints (("Goal" :induct (s260-reply-induct s g rows)
           :in-theory (union-theories '(s260-reply-induct s260-admissible-responses-p s260-response-line s260-v2-response-line
                         endp atom car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-v2-response-advance (row (car rows))))
           :expand ((s260-admissible-responses-p rows (s14-ghost-view g)) (s260-response-line s rows)
                    (s260-v2-response-line rows (s14-ghost-view g)))
           :in-theory (theory 'minimal-theory))))
(defthm stories260k-rtl-transmits-the-reference-uart-frames-for-admissible-measured-replies
  (b* ((rows (s260-configured-run-from-reset history powerup)) (replies (s260-reply-stream (cdr rows))))
    (implies (and (acl2::tp-pins-p history) (s260-admissible-responses-p replies nil))
      (equal (s260-tx-line rows) (cons 1 (s260-v2-response-line replies nil)))))
  :hints (("Goal" :use (stories260k-rtl-every-transmitted-bit-follows-the-measured-response-sequence
          (:instance s260-v2-on-admissible-responses (s (s260-after-tx-reset)) (g nil)
                     (rows (s260-reply-stream (cdr (s260-configured-run-from-reset history powerup))))))
          :in-theory (union-theories '((:e s260-after-tx-reset) (:e s14-ghost-agrees) (:e s14-ghost-view))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
