(in-package "SV")

(include-book "embedding-frame-buffer-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))

; Each pending record is (owner . model-word-address). The datapath keeps
; only an owner and a count. The observer recovers the ordered addresses.
(defun fq468-projection-ddr-same-owner (owner pending)
  (if (endp pending)
      (null pending)
    (and (equal (caar pending) owner)
         (fq468-projection-ddr-same-owner owner (cdr pending)))))

(defund fq468-projection-ddr-consistent (owner count pending)
  (and (equal count (len pending))
       (cond ((equal owner 0) (null pending))
             ((equal owner 1) (and (consp pending) (<= count 8)
                                   (fq468-projection-ddr-same-owner owner pending)))
             ((equal owner 2) (and (equal count 1)
                                   (fq468-projection-ddr-same-owner owner pending)))
             (t nil))))

(defund fq468-projection-ddr-transfer-p (valid ready map k outs)
  (and (equal (fq468-frame-buffer-pin map valid k outs) 1)
       (equal (fq468-frame-buffer-pin map ready k outs) 1)))

(defund fq468-projection-ddr-admission-owner (map k outs)
  (cond ((fq468-projection-ddr-transfer-p 'projection-request-valid 'projection-request-ready map k outs) 1)
        ((fq468-projection-ddr-transfer-p 'lookup-request-valid 'lookup-request-ready map k outs) 2)
        (t 0)))

(defund fq468-projection-ddr-retiring-p (map k outs)
  (equal (fq468-frame-buffer-pin map 'word-response-take k outs) 1))

(defund fq468-projection-ddr-next-pending (admitted response address pending)
  (let ((survivors (if response (cdr pending) pending)))
    (if (equal admitted 0) survivors
      (append survivors (list (cons admitted address))))))

(defund fq468-projection-ddr-admissible (owner count admitted response)
  (and (or (equal admitted 0)
           (and (equal admitted 1)
                (or (equal owner 0) (and (equal owner 1) (< count 8))))
           (and (equal admitted 2) (equal owner 0)))
       (implies response (< 0 count))))

(defund fq468-projection-ddr-next-owner (owner count admitted response)
  (cond ((and (equal owner 0) (not (equal admitted 0))) admitted)
        ((and response (equal count 1) (equal admitted 0)) 0)
        (t owner)))

(defund fq468-projection-ddr-next-count (count admitted response)
  (+ count (if (equal admitted 0) 0 1) (if response -1 0)))

(local (defthm fq468-projection-ddr-append-an-address-with-the-same-owner
  (implies (fq468-projection-ddr-same-owner owner pending)
           (fq468-projection-ddr-same-owner owner (append pending (list (cons owner address)))))))

(local (defthm fq468-projection-ddr-one-pending-address-has-its-owner
  (fq468-projection-ddr-same-owner owner (list (cons owner address)))))

(local (defthm fq468-projection-ddr-same-owner-head-and-tail
  (implies (fq468-projection-ddr-same-owner owner pending)
           (and (implies (consp pending) (equal (caar pending) owner))
                (fq468-projection-ddr-same-owner owner (cdr pending))))
  :rule-classes :forward-chaining))

(local (defthm fq468-projection-ddr-same-owner-is-a-proper-list
  (implies (fq468-projection-ddr-same-owner owner pending) (true-listp pending))
  :rule-classes :forward-chaining))

(local (defthm fq468-projection-ddr-younger-addresses-are-empty-at-count-one
  (implies (and (fq468-projection-ddr-same-owner owner pending) (equal (len (cdr pending)) 0))
           (equal (cdr pending) nil))
  :rule-classes ((:rewrite :backchain-limit-lst (1 0)))))

(defthm fq468-projection-ddr-one-clock-preserves-uniform-pending-ownership
  (implies (and (fq468-projection-ddr-consistent owner count pending)
                (fq468-projection-ddr-admissible owner count admitted response))
           (fq468-projection-ddr-consistent
            (fq468-projection-ddr-next-owner owner count admitted response)
            (fq468-projection-ddr-next-count count admitted response)
            (fq468-projection-ddr-next-pending admitted response address pending)))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-ddr-consistent fq468-projection-ddr-admissible
                            fq468-projection-ddr-next-owner fq468-projection-ddr-next-count
                            fq468-projection-ddr-next-pending)
                           (fq468-projection-ddr-same-owner))
           :do-not-induct t))
  :rule-classes nil)

; During CLEAR or a fault, accepted old ownership still drains. This clock
; contract prevents fresh requests when admission is closed and deliberately
; gives no useful-data claim for a response carrying a fault.
(defund fq468-projection-ddr-clock (map k outs)
  (let ((owner (fq468-frame-buffer-pin map 'ddr-owner k outs))
        (count (fq468-frame-buffer-pin map 'ddr-pending k outs))
        (admitted (fq468-projection-ddr-admission-owner map k outs))
        (response (fq468-projection-ddr-retiring-p map k outs)))
    (and (fq468-projection-ddr-admissible owner count admitted response)
         (iff (equal (fq468-frame-buffer-pin map 'word-request-take k outs) 1) (not (equal admitted 0)))
         (implies (equal (fq468-frame-buffer-pin map 'admission-live k outs) 0) (equal admitted 0))
         (iff (fq468-projection-ddr-transfer-p 'projection-response-valid 'projection-response-ready map k outs)
              (and response (equal owner 1)))
         (iff (fq468-projection-ddr-transfer-p 'lookup-response-valid 'lookup-response-ready map k outs)
              (and response (equal owner 2)))
         (implies (equal admitted 1)
                  (equal (fq468-frame-buffer-pin map 'word-address k outs)
                         (fq468-frame-buffer-pin map 'projection-address k outs)))
         (implies (and response (equal owner 1))
                  (equal (fq468-frame-buffer-pin map 'projection-response-word k outs)
                         (fq468-frame-buffer-pin map 'word-response-word k outs)))
         (equal (fq468-frame-buffer-pin map 'ddr-owner (+ 2 k) outs)
                (fq468-projection-ddr-next-owner owner count admitted response))
         (equal (fq468-frame-buffer-pin map 'ddr-pending (+ 2 k) outs)
                (fq468-projection-ddr-next-count count admitted response)))))

(defund fq468-projection-ddr-pending-after-clock (map k outs pending)
  (fq468-projection-ddr-next-pending (fq468-projection-ddr-admission-owner map k outs)
    (fq468-projection-ddr-retiring-p map k outs) (fq468-frame-buffer-pin map 'word-address k outs) pending))

(defun fq468-projection-ddr-pending-after (n k map outs pending)
  (if (zp n)
      pending
    (fq468-projection-ddr-pending-after (1- n) (+ 2 k) map outs
      (fq468-projection-ddr-pending-after-clock map k outs pending))))

(defun fq468-projection-ddr-clock-window (n k map outs)
  (if (zp n) t
    (and (fq468-projection-ddr-clock map k outs)
         (fq468-projection-ddr-clock-window (1- n) (+ 2 k) map outs))))

(defthm fq468-projection-ddr-pending-ownership-follows-the-observed-prefix
  (let ((end (fq468-after-clocks n k)))
    (implies (and (fq468-projection-ddr-clock-window n k map outs)
                  (fq468-projection-ddr-consistent (fq468-frame-buffer-pin map 'ddr-owner k outs)
                    (fq468-frame-buffer-pin map 'ddr-pending k outs) pending))
             (fq468-projection-ddr-consistent (fq468-frame-buffer-pin map 'ddr-owner end outs)
               (fq468-frame-buffer-pin map 'ddr-pending end outs)
               (fq468-projection-ddr-pending-after n k map outs pending))))
  :hints (("Goal" :induct (fq468-projection-ddr-pending-after n k map outs pending)
           :in-theory (e/d (fq468-projection-ddr-pending-after fq468-projection-ddr-clock-window fq468-after-clocks)
                            (fq468-frame-buffer-pin fq468-projection-ddr-consistent fq468-projection-ddr-clock
                             fq468-projection-ddr-pending-after-clock))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :in-theory (enable fq468-projection-ddr-pending-after-clock fq468-projection-ddr-clock)
           :use ((:instance fq468-projection-ddr-one-clock-preserves-uniform-pending-ownership
                   (owner (fq468-frame-buffer-pin map 'ddr-owner k outs))
                   (count (fq468-frame-buffer-pin map 'ddr-pending k outs))
                   (admitted (fq468-projection-ddr-admission-owner map k outs))
                   (response (fq468-projection-ddr-retiring-p map k outs))
                   (address (fq468-frame-buffer-pin map 'word-address k outs))))
           :do-not-induct t))
  :rule-classes nil)

; The platform service contract is placed at the common datapath port, where
; the older owner's request address is recovered from the ordered history.
(defthm fq468-projection-ddr-route-delivers-the-original-request-word
  (let* ((end (fq468-after-clocks n k))
         (prefix (fq468-projection-ddr-pending-after n k map outs pending))
         (word (nth (cdar prefix) image)))
    (implies (and (fq468-projection-ddr-clock-window n k map outs)
                  (fq468-projection-ddr-consistent (fq468-frame-buffer-pin map 'ddr-owner k outs)
                    (fq468-frame-buffer-pin map 'ddr-pending k outs) pending)
                  (fq468-projection-ddr-clock map end outs)
                  (fq468-projection-ddr-transfer-p 'projection-response-valid 'projection-response-ready map end outs)
                  (equal (fq468-frame-buffer-pin map 'word-response-fault end outs) 0)
                  (implies (and (consp prefix) (fq468-projection-ddr-retiring-p map end outs))
                           (equal (fq468-frame-buffer-pin map 'word-response-word end outs) word)))
             (and (consp prefix) (equal (caar prefix) 1)
                  (equal (fq468-frame-buffer-pin map 'projection-response-word end outs) word))))
  :hints (("Goal"
           :use fq468-projection-ddr-pending-ownership-follows-the-observed-prefix
           :in-theory (e/d (fq468-projection-ddr-clock fq468-projection-ddr-consistent)
                            (fq468-frame-buffer-pin fq468-projection-ddr-clock-window fq468-projection-ddr-pending-after
                             fq468-after-clocks fq468-projection-ddr-retiring-p
                             fq468-projection-ddr-admission-owner fq468-projection-ddr-admissible
                             fq468-projection-ddr-next-owner fq468-projection-ddr-next-count nth))
           :do-not-induct t))
  :rule-classes nil)
