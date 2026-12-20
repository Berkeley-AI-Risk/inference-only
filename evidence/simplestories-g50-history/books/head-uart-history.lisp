(in-package "SV")

(include-book "head-uart-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-publication-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "head-uart-serial-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-uart-reply-byte (index token crc)
  (case index
    (0 90)
    (1 129)
    (2 (loghead 8 token))
    (3 (logtail 8 token))
    (otherwise crc)))

(defund fq468-uart-reply-clock (uart k outs)
  (let* ((next (+ 2 k))
         (index (fq468-projection-tile-pin 'response-index uart k outs))
         (token (fq468-projection-tile-pin 'response-token uart k outs))
         (crc (fq468-projection-tile-pin 'response-crc uart k outs))
         (ready (equal (fq468-projection-tile-pin 'byte-ready uart k outs) 1)))
    (and (equal (fq468-projection-tile-pin 'reset-n uart k outs) 1)
         (equal (fq468-projection-tile-pin 'phase uart k outs) 3)
         (natp index) (< index 5)
         (equal (fq468-projection-tile-pin 'response-kind uart k outs) 129)
         (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1)
         (equal (fq468-projection-tile-pin 'byte uart k outs) (fq468-uart-reply-byte index token crc))
         (equal (fq468-projection-tile-pin 'computed-crc uart k outs) (fq468-uart-token-crc token))
         (equal (fq468-projection-tile-pin 'phase uart next outs)
                (if (and ready (equal index 4)) 4 3))
         (equal (fq468-projection-tile-pin 'response-index uart next outs)
                (if (and ready (< index 4)) (+ 1 index) index))
         (equal (fq468-projection-tile-pin 'response-crc uart next outs)
                (if (equal index 0) (fq468-uart-token-crc token) crc))
         (equal (fq468-projection-tile-pin 'response-kind uart next outs) 129)
         (equal (fq468-projection-tile-pin 'response-token uart next outs) token))))

(defund fq468-uart-reply-owned (token uart k outs)
  (let ((phase (fq468-projection-tile-pin 'phase uart k outs))
        (index (fq468-projection-tile-pin 'response-index uart k outs)))
    (and (member-equal phase '(3 4))
         (natp index) (< index 5)
         (equal (fq468-projection-tile-pin 'response-token uart k outs) token)
         (implies (< 0 index)
                  (equal (fq468-projection-tile-pin 'response-crc uart k outs)
                         (fq468-uart-token-crc token))))))

(defund fq468-uart-reply-pending (token uart k outs)
  (if (equal (fq468-projection-tile-pin 'phase uart k outs) 3)
      (nthcdr (fq468-projection-tile-pin 'response-index uart k outs)
              (fq468-uart-step-frame token))
    nil))

(defun fq468-uart-reply-window (n k uart outs)
  (if (zp n)
      t
    (and (fq468-uart-reply-clock uart k outs)
         (fq468-uart-reply-window (1- n) (+ 2 k) uart outs))))

(defun fq468-uart-reply-transfers (n k uart outs)
  (if (zp n)
      nil
    (let ((tail (fq468-uart-reply-transfers (1- n) (+ 2 k) uart outs)))
      (if (and (equal (fq468-projection-tile-pin 'byte-ready uart k outs) 1)
               (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1))
          (cons (fq468-projection-tile-pin 'byte uart k outs) tail)
        tail))))

(local
 (defthm fq468-uart-reply-clock-consumes-only-the-owned-byte
   (implies (and (fq468-uart-reply-clock uart k outs)
                 (fq468-uart-reply-owned token uart k outs))
            (and (fq468-uart-reply-owned token uart (+ 2 k) outs)
                 (equal (fq468-uart-reply-pending token uart k outs)
                        (if (equal (fq468-projection-tile-pin 'byte-ready uart k outs) 1)
                            (cons (fq468-projection-tile-pin 'byte uart k outs)
                                  (fq468-uart-reply-pending token uart (+ 2 k) outs))
                          (fq468-uart-reply-pending token uart (+ 2 k) outs)))
                 (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1)))
   :hints (("Goal" :in-theory (e/d (fq468-uart-reply-clock fq468-uart-reply-owned
                                    fq468-uart-reply-pending fq468-uart-step-frame
                                    fq468-uart-reply-byte)
                                   (fq468-uart-token-crc loghead logtail))
            :do-not-induct t))
   :rule-classes nil))

(defthm fq468-uart-reply-transfers-consume-the-frame-prefix
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (fq468-uart-reply-owned token uart k outs)
                  (fq468-uart-reply-window n k uart outs))
             (and (fq468-uart-reply-owned token uart end outs)
                  (equal (append (fq468-uart-reply-transfers n k uart outs)
                                 (fq468-uart-reply-pending token uart end outs))
                         (fq468-uart-reply-pending token uart k outs)))))
  :hints (("Goal" :induct (fq468-uart-reply-window n k uart outs)
           :in-theory (disable fq468-uart-reply-owned fq468-uart-reply-pending
                               fq468-uart-reply-clock))
          ("Subgoal *1/2" :use fq468-uart-reply-clock-consumes-only-the-owned-byte))
  :rule-classes nil)

(defthm fq468-uart-completed-reply-transfers-the-five-owned-bytes
  (let ((end (+ k (* 2 n))))
    (implies (and (natp n) (natp k)
                  (equal (fq468-projection-tile-pin 'phase uart k outs) 3)
                  (equal (fq468-projection-tile-pin 'response-index uart k outs) 0)
                  (equal (fq468-projection-tile-pin 'response-token uart k outs) token)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 4)
                  (fq468-uart-reply-window n k uart outs))
             (equal (fq468-uart-reply-transfers n k uart outs)
                    (fq468-uart-step-frame token))))
  :hints (("Goal" :use fq468-uart-reply-transfers-consume-the-frame-prefix
           :in-theory (e/d (fq468-uart-reply-owned fq468-uart-reply-pending)
                           (fq468-uart-reply-window fq468-uart-reply-transfers
                            fq468-uart-step-frame))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-uart-byte-launch (uart k outs)
  (and (equal (fq468-projection-tile-pin 'byte-valid uart k outs) 1)
       (equal (fq468-projection-tile-pin 'byte-ready uart k outs) 1)))

(defun fq468-uart-reply-launches-match-transmitter (n k uart tx outs)
  (if (zp n)
      t
    (and (equal (fq468-projection-tile-pin 'byte-ready uart k outs)
                (if (equal (car (fq468-uart-tx-sample tx k outs)) 1) 0 1))
         (implies (fq468-uart-byte-launch uart k outs)
                  (let ((byte (fq468-projection-tile-pin 'byte uart k outs)))
                    (and (unsigned-byte-p 8 byte)
                         (equal (fq468-uart-tx-sample tx (+ 2 k) outs)
                                (fq468-uart-tx-launched byte))
                         (fq468-uart-tx-window 2170 (+ 2 k) tx outs))))
         (fq468-uart-reply-launches-match-transmitter (1- n) (+ 2 k) uart tx outs))))

(defun fq468-uart-reply-pad-characters (n k uart tx outs)
  (if (zp n)
      nil
    (let ((tail (fq468-uart-reply-pad-characters (1- n) (+ 2 k) uart tx outs)))
      (if (fq468-uart-byte-launch uart k outs)
          (cons (fq468-uart-pad-window 2170 (+ 2 k) tx outs) tail)
        tail))))

(defun fq468-uart-framed-reply (bytes)
  (if (endp bytes)
      nil
    (cons (fq468-uart-framed-character 2170 0 (car bytes))
          (fq468-uart-framed-reply (cdr bytes)))))

(defthm fq468-uart-transferred-reply-bytes-match-the-observed-pad-characters
  (implies (and (natp n) (natp k)
                (fq468-uart-reply-launches-match-transmitter n k uart tx outs))
           (equal (fq468-uart-reply-pad-characters n k uart tx outs)
                  (fq468-uart-framed-reply (fq468-uart-reply-transfers n k uart outs))))
  :hints (("Goal" :induct (fq468-uart-reply-launches-match-transmitter n k uart tx outs)
           :in-theory (e/d (fq468-uart-byte-launch)
                           (fq468-uart-pad-window fq468-uart-tx-window fq468-uart-tx-sample
                            fq468-uart-framed-character)))
          ("Subgoal *1/2"
           :use ((:instance fq468-uart-launched-byte-owns-the-full-2170-sample-pad-window
                            (k (+ 2 k)) (byte (fq468-projection-tile-pin 'byte uart k outs))))))
  :rule-classes nil)

(defund fq468-uart-accepted-token-capture (token uart k outs)
  (let ((next (+ 2 k)))
    (and (equal (fq468-projection-tile-pin 'phase uart k outs) 2)
         (equal (fq468-projection-tile-pin 'clear-pending uart k outs) 0)
         (equal (fq468-projection-tile-pin 'result-ready uart k outs) 1)
         (equal (fq468-projection-tile-pin 'result-valid uart k outs) 1)
         (equal (fq468-projection-tile-pin 'result-token uart k outs) token)
         (equal (fq468-projection-tile-pin 'phase uart next outs) 3)
         (equal (fq468-projection-tile-pin 'response-index uart next outs) 0)
         (equal (fq468-projection-tile-pin 'response-token uart next outs) token))))

(defthm fq468-uart-captured-token-reaches-the-pad-as-a-complete-step-frame
  (let* ((send (+ 2 k)) (end (+ send (* 2 n))))
    (implies (and (natp k) (natp n)
                  (fq468-uart-accepted-token-capture token uart k outs)
                  (fq468-uart-reply-window n send uart outs)
                  (fq468-uart-reply-launches-match-transmitter n send uart tx outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 4))
             (equal (fq468-uart-reply-pad-characters n send uart tx outs)
                    (fq468-uart-framed-reply (fq468-uart-step-frame token)))))
  :hints (("Goal"
           :use ((:instance fq468-uart-completed-reply-transfers-the-five-owned-bytes (k (+ 2 k)))
                 (:instance fq468-uart-transferred-reply-bytes-match-the-observed-pad-characters
                            (k (+ 2 k))))
           :in-theory (e/d (fq468-uart-accepted-token-capture)
                           (fq468-uart-reply-window fq468-uart-reply-launches-match-transmitter
                            fq468-uart-reply-transfers fq468-uart-reply-pad-characters
                            fq468-uart-framed-reply fq468-uart-step-frame))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-uart-published-head-maximum-owns-the-five-serialized-characters
  (let* ((terminal (+ k (* 2 scan-clocks)))
         (accept (+ terminal (* 2 terminal-clocks)))
         (send (+ 2 accept))
         (end (+ send (* 2 send-clocks)))
         (winner (hc-tuple-id (fq468-head-best-row argmax terminal outs)))
         (offered (fq468-projection-tile-pin 'token shell accept outs)))
    (implies (and (natp k) (natp scan-clocks) (natp terminal-clocks) (natp send-clocks)
                  (integerp basis)
                  (equal (fq468-projection-tile-pin 'phase argmax k outs) 1)
                  (equal (fq468-projection-tile-pin 'expected-row argmax k outs) 0)
                  (not (fq468-head-best-row argmax k outs))
                  (equal (fq468-projection-tile-pin 'phase argmax terminal outs) 2)
                  (fq468-head-greedy-window scan-clocks k logits basis argmax outs)
                  (fq468-head-publication-ranked winner slot shell terminal outs)
                  (fq468-head-publication-window terminal-clocks terminal winner slot shell outs)
                  (fq468-head-publication-clock winner slot shell accept outs)
                  (equal (fq468-projection-tile-pin 'phase shell accept outs) 22)
                  (equal (fq468-projection-tile-pin 'token-transfer shell accept outs) 1)
                  (fq468-uart-accepted-token-capture offered uart accept outs)
                  (fq468-uart-reply-window send-clocks send uart outs)
                  (fq468-uart-reply-launches-match-transmitter send-clocks send uart tx outs)
                  (equal (fq468-projection-tile-pin 'phase uart end outs) 4))
             (equal (fq468-uart-reply-pad-characters send-clocks send uart tx outs)
                    (fq468-uart-framed-reply
                     (fq468-uart-step-frame
                      (hc-tuple-id
                       (hc-first-maximum (fq468-head-model-prefix 4019 logits) basis)))))))
  :hints (("Goal"
           :use ((:instance fq468-head-complete-scan-keeps-the-smallest-indexed-maximum
                            (n scan-clocks) (candidate nil))
                 (:instance fq468-head-public-offer-is-the-retained-winner-through-stalls
                            (n terminal-clocks) (k (+ k (* 2 scan-clocks)))
                            (winner (hc-tuple-id (fq468-head-best-row argmax (+ k (* 2 scan-clocks)) outs))))
                 (:instance fq468-uart-captured-token-reaches-the-pad-as-a-complete-step-frame
                            (n send-clocks)
                            (k (+ k (* 2 scan-clocks) (* 2 terminal-clocks)))
                            (token (fq468-projection-tile-pin 'token shell
                                     (+ k (* 2 scan-clocks) (* 2 terminal-clocks)) outs))))
           :in-theory (disable fq468-head-greedy-window fq468-head-best-row
                               fq468-head-publication-ranked fq468-head-publication-window
                               fq468-head-publication-clock fq468-uart-accepted-token-capture
                               fq468-uart-reply-window fq468-uart-reply-launches-match-transmitter
                               fq468-uart-reply-pad-characters fq468-uart-framed-reply
                               fq468-uart-step-frame hc-first-maximum fq468-head-model-prefix)
           :do-not-induct t))
  :rule-classes nil)
