(in-package "SV")

(include-book "kv-ddr-shared-write-backend" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund fq468-kv-ddr-raw-transfer (k envs outs)
  (and (equal (fq468-kv-ddr-request-app-edge k envs) 1)
       (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-valid k outs) 1)
       (equal (fq468-kv-ddr-shared-raw-ready k envs) 1)))

(defund fq468-kv-ddr-raw-write-transfer (k envs outs)
  (and (fq468-kv-ddr-raw-transfer k envs outs)
       (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write k outs) 1)))

(defund fq468-kv-ddr-write-to-word (address k envs outs)
  (and (fq468-kv-ddr-raw-write-transfer k envs outs)
       (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address k outs) address)))

; The reference image changes only on an accepted raw write. A read at a
; given application clock consults the image before that clock's command.
(defun fq468-kv-ddr-accepted-write-image (n k envs outs memory)
  (if (zp n)
      memory
    (fq468-kv-ddr-accepted-write-image
     (1- n) (+ 2 k) envs outs
     (if (fq468-kv-ddr-raw-write-transfer k envs outs)
         (acons (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address k outs)
                (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data k outs)
                memory)
       memory))))

(defun fq468-kv-ddr-no-write-to-word-window (n address k envs outs)
  (if (zp n)
      t
    (and (not (fq468-kv-ddr-write-to-word address k envs outs))
         (fq468-kv-ddr-no-write-to-word-window (1- n) address (+ 2 k) envs outs))))

(defthm fq468-kv-ddr-accepted-write-image-keeps-a-word-without-an-overwrite
  (implies (fq468-kv-ddr-no-write-to-word-window n address k envs outs)
           (equal (assoc-equal address (fq468-kv-ddr-accepted-write-image n k envs outs memory))
                  (assoc-equal address memory)))
  :hints (("Goal"
           :induct (fq468-kv-ddr-accepted-write-image n k envs outs memory)
           :in-theory (e/d (fq468-kv-ddr-write-to-word)
                           (fq468-kv-ddr-raw-write-transfer fq468-kv-ddr-shared-backend-pin))
           :do-not '(generalize eliminate-destructors)))
  :rule-classes nil)

(defthm fq468-kv-ddr-latest-accepted-write-defines-the-word-at-a-later-read
  (implies (and (natp n)
                (fq468-kv-ddr-write-to-word address k envs outs)
                (fq468-kv-ddr-no-write-to-word-window n address (+ 2 k) envs outs))
           (equal (assoc-equal address (fq468-kv-ddr-accepted-write-image (+ 1 n) k envs outs memory))
                  (cons address (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data k outs))))
  :hints (("Goal"
           :use ((:instance fq468-kv-ddr-accepted-write-image-keeps-a-word-without-an-overwrite
                   (k (+ 2 k))
                   (memory (acons (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address k outs)
                                  (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data k outs)
                                  memory))))
           :expand ((fq468-kv-ddr-accepted-write-image (+ 1 n) k envs outs memory))
           :in-theory (e/d (fq468-kv-ddr-write-to-word)
                           (fq468-kv-ddr-accepted-write-image fq468-kv-ddr-no-write-to-word-window
                            fq468-kv-ddr-raw-write-transfer fq468-kv-ddr-shared-backend-pin))
           :do-not-induct t))
  :rule-classes nil)

(defund fq468-kv-ddr-raw-response-data (k envs)
  (svex-env-lookup "private_endpoint_rsp_data_i" (nth k envs)))

; For a caller-selected response paired by the platform to this read, the
; successful word is the ordered image at acceptance. Pairing and service
; timing are premises about the external controller and its memory.
(defund fq468-kv-ddr-paired-ordered-read (n start reply memory envs outs)
  (let* ((read-clock (+ start (* 2 n)))
         (address (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address read-clock outs))
         (image (fq468-kv-ddr-accepted-write-image n start envs outs memory)))
    (and (natp n) (natp start) (natp reply)
         (< read-clock reply)
         (fq468-kv-ddr-raw-transfer read-clock envs outs)
         (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-write read-clock outs) 0)
         (equal (fq468-kv-ddr-request-app-edge reply envs) 1)
         (equal (lhs-eval-zx '("private_endpoint_rsp_valid_i") (nth reply envs)) 1)
         (equal (lhs-eval-zx '("private_endpoint_rsp_error_i") (nth reply envs)) 0)
         (assoc-equal address image)
         (equal (fq468-kv-ddr-raw-response-data reply envs) (cdr (assoc-equal address image))))))

(defthm fq468-kv-ddr-paired-ordered-read-returns-the-latest-accepted-word
  (let ((outs (fq468-outputs envs initst)))
    (implies (and (natp n) (natp k)
                  (fq468-kv-ddr-write-to-word address k envs outs)
                  (fq468-kv-ddr-no-write-to-word-window n address (+ 2 k) envs outs)
                  (equal (fq468-kv-ddr-shared-backend-pin 'raw 'raw-address (+ 2 k (* 2 n)) outs) address)
                  (fq468-kv-ddr-paired-ordered-read (+ 1 n) k reply memory envs outs))
             (equal (fq468-kv-ddr-raw-response-data reply envs)
                    (fq468-kv-ddr-shared-backend-pin 'raw 'raw-data k outs))))
  :hints (("Goal"
           :use ((:instance fq468-kv-ddr-latest-accepted-write-defines-the-word-at-a-later-read
                   (outs (fq468-outputs envs initst))))
           :in-theory (e/d (fq468-kv-ddr-paired-ordered-read)
                           (fq468-outputs fq468-kv-ddr-accepted-write-image fq468-kv-ddr-no-write-to-word-window
                            fq468-kv-ddr-write-to-word fq468-kv-ddr-raw-response-data fq468-kv-ddr-raw-transfer
                            fq468-kv-ddr-request-app-edge fq468-kv-ddr-shared-backend-pin))
           :do-not-induct t))
  :rule-classes nil)
