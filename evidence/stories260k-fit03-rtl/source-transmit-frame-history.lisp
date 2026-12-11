(in-package "SV")
(include-book "source-transmit-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-reply-frame-clocks-left (k bit elapsed)
  (- (* 2341 (- 5 (nfix k))) (+ (* 234 (nfix bit)) (nfix elapsed))))

(defun s03-next-reply-frame-cursor (k bit elapsed)
  (cond ((and (< (nfix bit) 10) (< (nfix elapsed) 233))
         (list k bit (1+ (nfix elapsed))))
        ((< (nfix bit) 10) (list k (1+ (nfix bit)) 0))
        (t (list (1+ (nfix k)) 0 0))))

(defun s03-reference-reply-frame-bits (clocks kind token k bit elapsed)
  (if (zp clocks) nil
    (b* (((list next-k next-bit next-elapsed) (s03-next-reply-frame-cursor k bit elapsed)))
      (cons (acl2::tp-tx-pin (list (nthcdr k (s14-tx-frame kind token)) (+ (* 234 bit) elapsed)))
            (s03-reference-reply-frame-bits (1- clocks) kind token next-k next-bit next-elapsed)))))

(local (defthmd s03-each-nonfinal-uart-frame-clock-advances-a-valid-cursor-and-reduces-the-budget
  (implies (s03-valid-transmit-frame-cursor-p k bit elapsed)
    (b* (((list next-k next-bit next-elapsed) (s03-next-reply-frame-cursor k bit elapsed))
         (left (s03-reply-frame-clocks-left k bit elapsed)))
      (and (posp left)
           (equal (s03-reply-frame-clocks-left next-k next-bit next-elapsed) (1- left))
           (implies (< 1 left) (s03-valid-transmit-frame-cursor-p next-k next-bit next-elapsed)))))
  :hints (("Goal" :in-theory (enable s03-valid-transmit-frame-cursor-p s03-next-reply-frame-cursor
                                      s03-reply-frame-clocks-left unsigned-byte-p integer-range-p)))))

(defun s03-observe-released-reply-frame (pins prior common)
  (if (endp pins) (mv nil t)
    (b* ((env (s03-source-edge-environment prior (car pins) common))
         ((mv next pre &) (s03-work-edge env))
         ((mv following quiet) (s03-observe-released-reply-frame (cdr pins) next common)))
      (mv (cons (svex-env-lookup "uart_tx" pre) following)
          (and (equal (car (car pins)) 1)
               (s03-quiet-transmit-command-p (s03-transmit-command pre)) quiet)))))

(local (defthmd s03-the-observed-reply-wire-is-the-reference-bit-on-one-valid-released-clock
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (car pins) 1)
                  (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token) (unsigned-byte-p 8 stale-crc)
                  (s03-valid-transmit-frame-cursor-p k bit elapsed)
                  (equal (s03-saved-transmitter prior) (s14-frame-state kind token k bit elapsed stale-crc)))
      (equal (svex-env-lookup "uart_tx" pre)
             (acl2::tp-tx-pin (list (nthcdr k (s14-tx-frame kind token)) (+ (* 234 bit) elapsed))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-source-uart-drives-the-reference-reply-bit-at-every-frame-position
                            (tok token))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths '("tx_ready" "uart_tx")) (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-configured-source-edge s03-measured-paths
                                        (:e svar) (:e s03-known-measured-paths-p) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-measured-quiet-prefix-step-advances-the-saved-uart-frame-cursor
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((list next-k next-bit next-elapsed) (s03-next-reply-frame-cursor k bit elapsed)))
    (implies (and (equal (car pins) 1) (s03-quiet-transmit-command-p (s03-transmit-command pre))
                  (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token) (unsigned-byte-p 8 stale-crc)
                  (s03-valid-transmit-frame-cursor-p k bit elapsed)
                  (equal (s03-saved-transmitter prior) (s14-frame-state kind token k bit elapsed stale-crc))
                  (< 1 (s03-reply-frame-clocks-left k bit elapsed)))
      (equal (s03-saved-transmitter next) (s14-frame-state kind token next-k next-bit next-elapsed stale-crc))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-source-frame-without-another-response-advances-by-one-uart-clock
                            (tok token)))
           :in-theory (e/d (s03-valid-transmit-frame-cursor-p s03-next-reply-frame-cursor
                            s03-reply-frame-clocks-left unsigned-byte-p integer-range-p)
                           (s14-frame-state s03-saved-transmitter s03-work-edge s03-source-edge-environment
                            s03-quiet-transmit-command-p s03-transmit-command))))))

(local (defun s03-reply-frame-history-induction (pins prior common k bit elapsed)
  (if (endp pins) (list prior k bit elapsed)
    (b* (((mv next & &) (s03-work-edge (s03-source-edge-environment prior (car pins) common)))
         ((list next-k next-bit next-elapsed) (s03-next-reply-frame-cursor k bit elapsed)))
      (s03-reply-frame-history-induction (cdr pins) next common next-k next-bit next-elapsed)))))

(defthm stories260k-fit03-released-source-uart-reply-prefixes-match-the-reference-five-byte-frame
  (b* (((mv bits quiet) (s03-observe-released-reply-frame pins prior common)))
    (implies (and (unsigned-byte-p 8 kind) (unsigned-byte-p 9 token) (unsigned-byte-p 8 stale-crc)
                  (s03-valid-transmit-frame-cursor-p k bit elapsed)
                  (equal (s03-saved-transmitter prior) (s14-frame-state kind token k bit elapsed stale-crc))
                  (<= (len pins) (s03-reply-frame-clocks-left k bit elapsed)) quiet)
      (equal bits (s03-reference-reply-frame-bits (len pins) kind token k bit elapsed))))
  :hints (("Goal"
           :induct (s03-reply-frame-history-induction pins prior common k bit elapsed)
           :in-theory (disable s14-frame-state s03-saved-transmitter s03-work-edge s03-source-edge-environment
                               s03-quiet-transmit-command-p s03-transmit-command s03-reply-frame-clocks-left
                               s03-valid-transmit-frame-cursor-p s03-next-reply-frame-cursor acl2::tp-tx-pin s14-tx-frame))
          ("Subgoal *1/2"
           :use (s03-each-nonfinal-uart-frame-clock-advances-a-valid-cursor-and-reduces-the-budget
                 (:instance s03-the-observed-reply-wire-is-the-reference-bit-on-one-valid-released-clock (pins (car pins)))
                 (:instance s03-measured-quiet-prefix-step-advances-the-saved-uart-frame-cursor (pins (car pins))))
           :cases ((consp (cdr pins)))))
  :rule-classes nil)
