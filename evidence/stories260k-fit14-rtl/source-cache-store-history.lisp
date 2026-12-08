(in-package "SV")

(include-book "source-cache-plane-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; For any prefix of released clocks, the last observed write supplies the
; stored bit at its address. The theorem retains the start value if no write occurs.

(defund s260-cache-memory-bit (prefix idx sample)
  (4vec-part-select idx 1 (s260-pin (append prefix "ram_MEM") sample)))

(defund s260-saved-cache-bit (prefix idx prior)
  (b* (((mv & pre &) (s260-instrumented-rise prior '(1 1) (s260-source-configuration))))
    (s260-cache-memory-bit prefix idx pre)))

(defthmd s260-saved-cache-bit-denotes-at-any-released-low-sample
  (b* ((fixed (s260-source-configuration))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (member-equal prefix (s260-cache-planes))
             (equal (s260-cache-memory-bit prefix idx pre) (s260-saved-cache-bit prefix idx prior))))
  :hints (("Goal" :use
            (s260-every-plane-is-in-the-carried-cache-register-vector
             s260-cache-memory-registers-carry-to-the-next-low-sample
             (:instance s260-registers-ignore-serial-denotes
              (paths (s260-cache-memory-contacts)) (table (s260-instrumented-ports))
              (before prior) (fixed (s260-source-configuration)))
             (:instance s260-member-plane-is-in-the-carried-cache-vector (prefixes (s260-cache-planes))
              (ram-contacts (s260-cache-memory-contacts)) (read-contacts (s260-cache-issue-carried-contacts)))
             (:instance s260-equal-measured-port-vectors-agree-on-each-member
              (paths (s260-cache-memory-contacts)) (path (append prefix "ram_MEM"))
              (a (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) (s260-source-configuration))))
              (b (mv-nth 1 (s260-instrumented-rise prior '(1 1) (s260-source-configuration))))))
           :in-theory (union-theories
            '(s260-saved-cache-bit s260-cache-memory-bit s260-instrumented-rise
              mv-nth (:e binary-+) (:e zp) car-cons cdr-cons)
            (theory 'minimal-theory)))))

(defund s260-physical-plane-store-at-address (prefix idx pre)
  (b* (((list we & wa & di & &) (s260-expected-cache-plane-inputs prefix pre)))
    (and (equal we 1) (equal wa idx) (list (4vec-part-select 0 1 di)))))

(defthmd s260-saved-cache-bit-advances-by-the-physical-write
  (b* ((fixed (s260-source-configuration))
       ((mv next before &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (write (s260-physical-plane-store-at-address prefix idx before)))
    (implies (and (member-equal prefix (s260-cache-planes)) (bitp rx)
                  (s260-plane-bank-controls-in-range prefix before) (unsigned-byte-p 14 idx))
             (equal (s260-saved-cache-bit prefix idx next)
                    (if write (car write) (s260-saved-cache-bit prefix idx prior)))))
  :hints (("Goal" :use
            (s260-saved-cache-bit-denotes-at-any-released-low-sample
             (:instance stories260k-rtl-configured-cache-plane-state-advances-to-the-next-released-sample
              (pins (list 1 rx)) (rx 1)))
           :in-theory (union-theories
            '(s260-physical-plane-store-at-address s260-saved-cache-bit s260-cache-memory-bit
              s260-expected-cache-plane-inputs s260-bit-pins-are-four-state
              s260-pin (:e 4vec-p) (:e bitp) car-cons cdr-cons)
              (theory 'minimal-theory)))))

(defun s260-cache-plane-history-in-range-p (prefix pins prior)
  (if (atom pins) t
    (b* (((mv next pre &) (s260-instrumented-rise prior (car pins) (s260-source-configuration))))
      (and (equal (car pins) (list 1 (cadar pins))) (bitp (cadar pins))
           (s260-plane-bank-controls-in-range prefix pre)
           (s260-cache-plane-history-in-range-p prefix (cdr pins) next)))))

(defun s260-last-physical-cache-plane-store (prefix idx pins prior)
  (if (atom pins) nil
    (b* (((mv next pre &) (s260-instrumented-rise prior (car pins) (s260-source-configuration))))
      (or (s260-last-physical-cache-plane-store prefix idx (cdr pins) next)
          (s260-physical-plane-store-at-address prefix idx pre)))))

(defthmd s260-saved-cache-bit-advances-for-a-released-pin-pair
  (b* (((mv next before &) (s260-instrumented-rise prior p (s260-source-configuration)))
       (write (s260-physical-plane-store-at-address prefix idx before)))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (equal p (list 1 (cadr p))) (bitp (cadr p))
                  (s260-plane-bank-controls-in-range prefix before) (unsigned-byte-p 14 idx))
             (equal (s260-saved-cache-bit prefix idx next)
                    (if write (car write) (s260-saved-cache-bit prefix idx prior)))))
  :hints (("Goal" :use (:instance s260-saved-cache-bit-advances-by-the-physical-write (rx (cadr p)))
           :in-theory (theory 'minimal-theory))))

(defthmd stories260k-rtl-the-last-physical-store-determines-a-cache-plane-bit
  (implies (and (member-equal prefix (s260-cache-planes)) (unsigned-byte-p 14 idx)
                (s260-cache-plane-history-in-range-p prefix pins prior))
           (equal (s260-saved-cache-bit prefix idx
                    (s260-state-after-pins pins prior (s260-source-configuration)))
                  (let ((write (s260-last-physical-cache-plane-store prefix idx pins prior)))
                    (if write (car write) (s260-saved-cache-bit prefix idx prior)))))
  :hints (("Goal" :induct (s260-last-physical-cache-plane-store prefix idx pins prior)
           :in-theory (union-theories
             '(s260-cache-plane-history-in-range-p s260-last-physical-cache-plane-store
               s260-state-after-pins atom endp)
             (theory 'minimal-theory)))
          ("Subgoal *1/3"
           :use ((:instance s260-saved-cache-bit-advances-for-a-released-pin-pair (p (car pins)))
                 (:instance stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge
                  (pins (car pins)) (fixed (s260-source-configuration)))))))
