(in-package "SV")

(include-book "embedding-auth-bank-model-read" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "embedding-auth-ddr-return-selection" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/strings/decimal" :dir :system))

; This is the storage-side contract for a contiguous fill. Each accepted
; response matches its earlier issued address in the same fill.
(defun fq468-ordered-ddr-image-window (n prior start k outs image)
  (if (zp n)
      t
    (and (implies (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1)
                  (fq468-ddr-model-return prior start k outs image))
         (fq468-ordered-ddr-image-window (1- n) (+ 1 prior) start (+ 2 k) outs image))))

(local (defun fq468-ddr-image-window-selection-induction (offset prior k)
  (if (zp offset)
      (cons prior k)
    (fq468-ddr-image-window-selection-induction (1- offset) (+ 1 prior) (+ 2 k)))))

(defthm fq468-ordered-ddr-image-window-supplies-the-selected-return
  (let ((receive (fq468-after-clocks offset k)))
    (implies (and (natp offset) (natp tail) (natp prior)
                  (fq468-ordered-ddr-image-window (+ offset 1 tail) prior start k outs image)
                  (equal (fq468-ddr-fill-pin 'receive-seen receive outs) 1))
             (fq468-ddr-model-return (+ prior offset) start receive outs image)))
  :hints (("Goal"
           :induct (fq468-ddr-image-window-selection-induction offset prior k)
           :in-theory (e/d (fq468-ordered-ddr-image-window fq468-after-clocks)
                           (fq468-ddr-fill-pin fq468-ddr-model-return))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

; Qualify the acquired row at any accepted return. The remaining clocks in
; the same fill can be reused as the loaded-row hold window.
(defun fq468-bank-whole-fill-window (n bank route route-constraints state-map state-constraints
                                       write-map write-constraints port-constraints k envs outs)
  (if (zp n)
      t
    (and (fq468-bank-loaded-fill-clock bank route route-constraints state-map state-constraints write-map write-constraints k envs outs)
         (implies (equal (fq468-ddr-fill-pin 'receive-seen k outs) 1)
                  (and (fq468-clock port-constraints k envs outs)
                       (fq468-bank-write-samples-agree write-map k outs)))
         (fq468-bank-whole-fill-window (1- n) bank route route-constraints state-map state-constraints
                                       write-map write-constraints port-constraints (+ 2 k) envs outs))))

(defthm fq468-bank-whole-fill-window-supplies-the-surviving-fill-clocks
  (implies (fq468-bank-whole-fill-window n bank route route-constraints state-map state-constraints
                                       write-map write-constraints port-constraints k envs outs)
           (and (fq468-bank-ddr-fill-window n bank route route-constraints state-map state-constraints k envs outs)
                (fq468-bank-loaded-fill-window n bank route route-constraints state-map state-constraints
                                              write-map write-constraints k envs outs)))
  :hints (("Goal"
           :induct (fq468-bank-whole-fill-window n bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints k envs outs)
           :in-theory (e/d (fq468-bank-whole-fill-window fq468-bank-ddr-fill-window fq468-bank-loaded-fill-window
                            fq468-bank-loaded-fill-clock)
                           (fq468-bank-ddr-fill-clock fq468-ddr-fill-pin fq468-auth-bank-pin fq468-clock
                            fq468-bank-write-samples-agree unsigned-4vec-p))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-bank-whole-fill-splits-at-the-selected-return
  (let ((receive (fq468-after-clocks offset k)))
    (implies (and (natp offset) (natp tail)
                  (fq468-bank-whole-fill-window (+ offset 1 tail) bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints k envs outs))
             (and (fq468-bank-whole-fill-window offset bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints k envs outs)
                  (fq468-bank-loaded-fill-clock bank route route-constraints state-map state-constraints
                                                write-map write-constraints receive envs outs)
                  (implies (equal (fq468-ddr-fill-pin 'receive-seen receive outs) 1)
                           (and (fq468-clock port-constraints receive envs outs)
                                (fq468-bank-write-samples-agree write-map receive outs)))
                  (fq468-bank-whole-fill-window tail bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints (+ 2 receive) envs outs))))
  :hints (("Goal" :induct (fq468-after-clocks offset k)
           :in-theory (e/d (fq468-bank-whole-fill-window fq468-after-clocks)
                           (fq468-bank-loaded-fill-clock fq468-ddr-fill-pin fq468-clock fq468-bank-write-samples-agree))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(local (defthm fq468-bank-allocation-qualifies-its-parent-clock
  (implies (fq468-bank-ddr-allocation-clock bank route route-constraints state-map state-constraints k envs outs)
           (fq468-ddr-allocation-clock k envs outs))
  :hints (("Goal"
           :in-theory (e/d (fq468-bank-ddr-allocation-clock)
                           (fq468-ddr-allocation-clock fq468-bank-allocation-sample fq468-ddr-fill-pin
                            fq468-auth-bank-pin fq468-clock))))
  :rule-classes nil))

(defthm fq468-g50-bank-whole-fill-selects-and-qualifies-the-read-row
  (let* ((outs (fq468-outputs envs initst))
         (start (+ 2 k))
         (sealed (fq468-after-clocks fill-clocks start))
         (offset (fq468-ddr-fill-return-offset row fill-clocks start outs))
         (receive (fq468-after-clocks offset start))
         (loaded (+ 2 receive))
         (tail (- (- fill-clocks offset) 1)))
    (implies (and (natp fill-clocks) (natp row)
                  (fq468-bank-ddr-allocation-clock bank route route-constraints state-map state-constraints k envs outs)
                  (fq468-bank-whole-fill-window fill-clocks bank route route-constraints state-map state-constraints
                                                write-map write-constraints port-constraints start envs outs)
                  (fq468-ordered-ddr-image-window fill-clocks 0 start start outs image)
                  (equal (fq468-ddr-fill-pin 'received-seen sealed outs) (fq468-ddr-fill-pin 'size-seen sealed outs))
                  (< row (fq468-ddr-fill-pin 'size-seen sealed outs)))
             (and (natp offset) (< offset fill-clocks)
                  (fq468-bank-ddr-fill-window offset bank route route-constraints state-map state-constraints start envs outs)
                  (fq468-bank-ddr-fill-clock bank route route-constraints state-map state-constraints receive envs outs)
                  (equal (fq468-ddr-fill-pin 'receive-seen receive outs) 1)
                  (equal (fq468-ddr-fill-pin 'received-seen receive outs) row)
                  (fq468-ddr-model-return offset start receive outs image)
                  (fq468-clock port-constraints receive envs outs)
                  (fq468-clock write-constraints receive envs outs)
                  (fq468-bank-write-samples-agree write-map receive outs)
                  (fq468-bank-loaded-fill-window tail bank route route-constraints state-map state-constraints
                                                 write-map write-constraints loaded envs outs)
                  (equal (fq468-after-clocks tail loaded) sealed))))
  :hints (("Goal"
           :use ((:instance fq468-bank-allocation-qualifies-its-parent-clock (outs (fq468-outputs envs initst)))
                 (:instance fq468-bank-whole-fill-window-supplies-the-surviving-fill-clocks (n fill-clocks) (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-bank-ddr-fill-window-qualifies-the-parent-clock-history (n fill-clocks) (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-g50-completed-ddr-fill-selects-the-return-for-its-page-row (n fill-clocks))
                 (:instance fq468-bank-whole-fill-splits-at-the-selected-return
                   (k (+ 2 k)) (outs (fq468-outputs envs initst))
                   (offset (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst)))
                   (tail (- (- fill-clocks (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst))) 1)))
                 (:instance fq468-bank-whole-fill-window-supplies-the-surviving-fill-clocks
                   (n (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst)))
                   (k (+ 2 k)) (outs (fq468-outputs envs initst)))
                 (:instance fq468-bank-whole-fill-window-supplies-the-surviving-fill-clocks
                   (n (- (- fill-clocks (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst))) 1))
                   (k (+ 2 (fq468-after-clocks (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst)) (+ 2 k))))
                   (outs (fq468-outputs envs initst)))
                 (:instance fq468-ordered-ddr-image-window-supplies-the-selected-return
                   (prior 0) (start (+ 2 k)) (k (+ 2 k)) (outs (fq468-outputs envs initst))
                   (offset (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst)))
                   (tail (- (- fill-clocks (fq468-ddr-fill-return-offset row fill-clocks (+ 2 k) (fq468-outputs envs initst))) 1))))
           :in-theory (e/d (fq468-bank-loaded-fill-clock)
                           (fq468-outputs fq468-after-clocks fq468-ddr-fill-pin fq468-clock fq468-ddr-fill-window
                            fq468-ddr-allocation-clock fq468-ddr-fill-clock fq468-ddr-fill-return-offset
                            fq468-bank-ddr-allocation-clock fq468-auth-bank-pin fq468-ddr-model-return
                            fq468-bank-whole-fill-window fq468-bank-ddr-fill-window fq468-bank-ddr-fill-clock
                            fq468-bank-write-samples-agree fq468-bank-loaded-fill-window fq468-ordered-ddr-image-window
                            fq468-ddr-accepted-addresses unsigned-byte-p unsigned-4vec-p nth))
           :do-not-induct t))
  :rule-classes nil)
