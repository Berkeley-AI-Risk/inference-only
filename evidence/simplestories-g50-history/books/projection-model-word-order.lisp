(in-package "SV")

(include-book "projection-model-owner-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defun fq468-projection-model-pending-region (count address)
  (if (zp count) nil
    (cons (cons 1 address) (fq468-projection-model-pending-region (1- count) (+ 1 address)))))

(local (defthm fq468-projection-model-append-next-address
  (implies (and (natp count) (natp address))
           (equal (append (fq468-projection-model-pending-region count address)
                          (list (cons 1 (+ address count))))
                  (fq468-projection-model-pending-region (+ 1 count) address)))
  :hints (("Goal" :induct (fq468-projection-model-pending-region count address))
          ("Subgoal *1/1" :expand ((fq468-projection-model-pending-region 1 address))))))

(defthm fq468-projection-model-region-queue-retires-in-address-order
  (implies (and (natp base) (natp returned) (natp issued) (<= returned issued)
                (or (equal admitted 0) (equal admitted 1))
                (implies response (< returned issued)))
           (let* ((next-issued (+ issued (if (equal admitted 1) 1 0)))
                  (next-returned (+ returned (if response 1 0)))
                  (queue (fq468-projection-model-pending-region (- issued returned) (+ base returned))))
             (and (implies response (equal (car queue) (cons 1 (+ base returned))))
                  (equal (fq468-projection-ddr-next-pending admitted response (+ base issued) queue)
                         (fq468-projection-model-pending-region
                          (- next-issued next-returned) (+ base next-returned))))))
  :hints (("Goal"
           :in-theory (e/d (fq468-projection-ddr-next-pending) (fq468-projection-model-pending-region))
           :cases (response))
          ("Subgoal 2"
           :use ((:instance fq468-projection-model-append-next-address
                   (count (- issued returned)) (address (+ base returned)))))
          ("Subgoal 1"
           :expand ((fq468-projection-model-pending-region (- issued returned) (+ base returned)))
           :use ((:instance fq468-projection-model-append-next-address
                   (count (- issued (+ 1 returned))) (address (+ base returned 1))))))
  :rule-classes nil)

(defund fq468-projection-model-response-p (map k outs)
  (fq468-projection-ddr-transfer-p 'projection-response-valid 'projection-response-ready map k outs))

(defund fq468-projection-model-region-clock (base issued returned map k outs image)
  (let* ((admitted (fq468-projection-ddr-admission-owner map k outs))
         (reply (fq468-projection-ddr-retiring-p map k outs))
         (queue (fq468-projection-model-pending-region (- issued returned) (+ base returned))))
    (and (fq468-projection-ddr-clock map k outs)
         (or (equal admitted 0) (equal admitted 1))
         (implies (equal admitted 1) (equal (fq468-frame-buffer-pin map 'word-address k outs) (+ base issued)))
         (implies reply
                  (and (equal (fq468-frame-buffer-pin map 'word-response-fault k outs) 0)
                       (equal (fq468-frame-buffer-pin map 'word-response-word k outs) (nth (cdar queue) image)))))))

(local (defthm fq468-projection-model-region-queue-shape
  (implies (natp count)
           (and (equal (len (fq468-projection-model-pending-region count address)) count)
                (iff (consp (fq468-projection-model-pending-region count address)) (< 0 count))
                (implies (< 0 count)
                         (equal (caar (fq468-projection-model-pending-region count address)) 1))))
  :hints (("Goal" :induct (fq468-projection-model-pending-region count address)))))

(local (defthm fq468-projection-model-pending-region-is-projection-owned
  (implies (and (posp count) (not (equal owner 1)))
           (not (fq468-projection-ddr-same-owner owner
                  (fq468-projection-model-pending-region count address))))
  :hints (("Goal" :expand ((fq468-projection-model-pending-region count address))
           :in-theory (enable fq468-projection-ddr-same-owner)))))

(defthm fq468-projection-model-region-response-has-the-next-image-word
  (implies (and (natp base) (natp issued) (natp returned) (<= returned issued)
                (fq468-projection-model-region-clock base issued returned map k outs image)
                (fq468-projection-ddr-consistent (fq468-frame-buffer-pin map 'ddr-owner k outs)
                  (fq468-frame-buffer-pin map 'ddr-pending k outs)
                  (fq468-projection-model-pending-region (- issued returned) (+ base returned)))
                (fq468-projection-ddr-retiring-p map k outs))
           (and (< returned issued)
                (fq468-projection-model-response-p map k outs)
                (equal (fq468-frame-buffer-pin map 'projection-response-word k outs)
                       (nth (+ base returned) image))))
  :hints (("Goal" :use ((:instance fq468-projection-model-region-queue-retires-in-address-order
                          (admitted 0) (response t)))
           :in-theory (e/d (fq468-projection-model-region-clock fq468-projection-ddr-clock
                            fq468-projection-ddr-admissible fq468-projection-ddr-consistent
                            fq468-projection-model-response-p)
                           (fq468-frame-buffer-pin fq468-projection-ddr-admission-owner
                            fq468-projection-ddr-retiring-p fq468-projection-ddr-next-owner
                            fq468-projection-ddr-next-count fq468-projection-ddr-transfer-p
                            fq468-projection-ddr-same-owner fq468-projection-model-pending-region nth))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-model-region-invariant (base issued returned map k outs)
  (and (natp base) (natp issued) (natp returned) (<= returned issued)
       (fq468-projection-ddr-consistent (fq468-frame-buffer-pin map 'ddr-owner k outs)
         (fq468-frame-buffer-pin map 'ddr-pending k outs)
         (fq468-projection-model-pending-region (- issued returned) (+ base returned)))))

(defthm fq468-projection-model-region-retires-only-at-the-projection-port
  (implies (and (fq468-projection-model-region-invariant base issued returned map k outs)
                (fq468-projection-model-region-clock base issued returned map k outs image))
           (equal (fq468-projection-model-response-p map k outs)
                  (fq468-projection-ddr-retiring-p map k outs)))
  :hints (("Goal" :use fq468-projection-model-region-response-has-the-next-image-word
           :in-theory (e/d (fq468-projection-model-region-invariant fq468-projection-model-region-clock
                            fq468-projection-ddr-clock fq468-projection-model-response-p)
                           (fq468-frame-buffer-pin fq468-projection-ddr-consistent
                            fq468-projection-ddr-admissible fq468-projection-ddr-next-owner fq468-projection-ddr-next-count
                            fq468-projection-ddr-admission-owner fq468-projection-ddr-retiring-p
                            fq468-projection-ddr-transfer-p fq468-projection-model-pending-region nth))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-projection-model-next-issued (issued map k outs)
  (+ issued (if (equal (fq468-projection-ddr-admission-owner map k outs) 1) 1 0)))

(defund fq468-projection-model-next-returned (returned map k outs)
  (+ returned (if (fq468-projection-ddr-retiring-p map k outs) 1 0)))

(defthm fq468-projection-model-region-clock-preserves-its-cursors
  (implies (and (fq468-projection-model-region-invariant base issued returned map k outs)
                (fq468-projection-model-region-clock base issued returned map k outs image))
           (fq468-projection-model-region-invariant base
             (fq468-projection-model-next-issued issued map k outs)
             (fq468-projection-model-next-returned returned map k outs) map (+ 2 k) outs))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-region-response-has-the-next-image-word)
                 (:instance fq468-projection-model-region-queue-retires-in-address-order
                   (admitted (fq468-projection-ddr-admission-owner map k outs))
                   (response (fq468-projection-ddr-retiring-p map k outs)))
                 (:instance fq468-projection-ddr-one-clock-preserves-uniform-pending-ownership
                   (owner (fq468-frame-buffer-pin map 'ddr-owner k outs))
                   (count (fq468-frame-buffer-pin map 'ddr-pending k outs))
                   (pending (fq468-projection-model-pending-region (- issued returned) (+ base returned)))
                   (admitted (fq468-projection-ddr-admission-owner map k outs))
                   (response (fq468-projection-ddr-retiring-p map k outs)) (address (+ base issued))))
           :in-theory (e/d (fq468-projection-model-region-invariant fq468-projection-model-region-clock
                            fq468-projection-ddr-clock fq468-projection-model-next-issued fq468-projection-model-next-returned)
                           (fq468-frame-buffer-pin fq468-projection-model-pending-region fq468-projection-ddr-consistent
                            fq468-projection-ddr-admissible fq468-projection-ddr-next-owner fq468-projection-ddr-next-count
                            fq468-projection-ddr-admission-owner fq468-projection-ddr-retiring-p
                            fq468-projection-ddr-transfer-p fq468-projection-ddr-next-pending nth))
           :do-not-induct t))
  :rule-classes nil)

(defun fq468-projection-model-region-window (n k base issued returned map outs image)
  (if (zp n) t
    (and (fq468-projection-model-region-clock base issued returned map k outs image)
         (fq468-projection-model-region-window (1- n) (+ 2 k) base
           (fq468-projection-model-next-issued issued map k outs)
           (fq468-projection-model-next-returned returned map k outs) map outs image))))

(defun fq468-projection-model-observed-words (n k map outs)
  (if (zp n) nil
    (let ((rest (fq468-projection-model-observed-words (1- n) (+ 2 k) map outs)))
      (if (fq468-projection-model-response-p map k outs)
          (cons (fq468-frame-buffer-pin map 'projection-response-word k outs) rest)
        rest))))

(defun fq468-projection-model-image-words (count first image)
  (if (zp count) nil
    (cons (nth first image) (fq468-projection-model-image-words (1- count) (+ 1 first) image))))

(defthm fq468-projection-model-region-delivers-an-ordered-image-prefix
  (let ((actual (fq468-projection-model-observed-words n k map outs)))
    (implies (and (fq468-projection-model-region-invariant base issued returned map k outs)
                  (fq468-projection-model-region-window n k base issued returned map outs image))
             (equal actual (fq468-projection-model-image-words (len actual) (+ base returned) image))))
  :hints (("Goal" :induct (fq468-projection-model-region-window n k base issued returned map outs image)
           :in-theory (e/d (fq468-projection-model-region-window fq468-projection-model-observed-words
                            fq468-projection-model-image-words fq468-projection-model-next-returned)
                           (fq468-frame-buffer-pin fq468-projection-model-region-invariant fq468-projection-model-region-clock
                            fq468-projection-model-next-issued fq468-projection-ddr-retiring-p fq468-projection-model-response-p nth))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (fq468-projection-model-region-clock-preserves-its-cursors
                 fq468-projection-model-region-retires-only-at-the-projection-port
                 fq468-projection-model-region-response-has-the-next-image-word)
           :expand ((fq468-projection-model-region-window n k base issued returned map outs image))
           :in-theory (e/d (fq468-projection-model-next-returned fq468-projection-model-region-invariant)
                            (fq468-frame-buffer-pin fq468-projection-model-region-clock fq468-projection-model-region-window
                             fq468-projection-ddr-clock fq468-projection-ddr-consistent fq468-projection-model-next-issued
                             fq468-projection-ddr-retiring-p fq468-projection-model-response-p nth))
           :do-not-induct t))
  :rule-classes nil)

(local (defthm fq468-projection-next-image-tail
  (implies (natp address)
           (equal (cdr (nthcdr address image)) (nthcdr (+ 1 address) image)))
  :hints (("Goal" :expand ((nthcdr (+ 1 address) image))))))

(local (defthm fq468-projection-model-prefix-agrees-with-take-nthcdr
  (implies (and (natp count) (natp address))
           (equal (fq468-projection-model-image-words count address image)
                  (take count (nthcdr address image))))
  :hints (("Goal" :induct (fq468-projection-model-image-words count address image)
           :in-theory (disable nth nthcdr)
           :expand ((take count (nthcdr address image)))))))

(defthm fq468-projection-model-completed-region-supplies-its-exact-image-slice
  (let ((actual (fq468-projection-model-observed-words n k map outs)))
    (implies (and (natp base) (equal (len actual) word-count)
                  (equal (fq468-frame-buffer-pin map 'ddr-owner k outs) 0)
                  (equal (fq468-frame-buffer-pin map 'ddr-pending k outs) 0)
                  (fq468-projection-model-region-window n k base 0 0 map outs image))
             (equal actual (take word-count (nthcdr base image)))))
  :hints (("Goal"
           :use ((:instance fq468-projection-model-region-delivers-an-ordered-image-prefix
                   (issued 0) (returned 0)))
           :in-theory (e/d (fq468-projection-model-region-invariant fq468-projection-ddr-consistent)
                            (fq468-frame-buffer-pin fq468-projection-model-region-window
                             fq468-projection-model-observed-words fq468-projection-model-image-words
                             take nthcdr))
           :do-not-induct t))
  :rule-classes nil)
