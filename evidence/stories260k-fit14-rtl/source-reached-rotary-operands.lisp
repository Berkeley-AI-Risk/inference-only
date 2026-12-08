(in-package "SV")

(include-book "source-rotary-operand-register" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Follow a reached rotary instruction from the age-zero ROM request
; to the sign-extended arithmetic input on its third clock.

(defthmd s260-rotary-address-is-the-recorded-primitive-port
  (equal (cadr (assoc-equal :rotary (s260-sampled-bank-addresses pre)))
         (s260-pin '("core" "rotary_rom" . "AD") pre))
  :hints (("Goal" :expand ((:free (a b xs) (s260-bind-addresses (cons a b) xs))
                           (:free (a b) (s260-port-values (cons a b) pre))
                           (:free (a b) (take 1 (cons a b)))
                           (:free (a b) (nthcdr 1 (cons a b)))
                           (:free (xs) (nthcdr 0 xs)))
           :in-theory (union-theories '(s260-sampled-bank-addresses acons s260-pin endp atom assoc-equal
                       (:e s260-address-output-paths) (:e svar) (:e equal) (:e car) (:e cdr)
                       (:e consp) (:e zp) (:e binary-+) car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd s260-the-running-rotary-address-selects-the-reference-operand
  (b* ((tx (acl2::m5d-inflight rom s))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (eq (s14-read-bank key) :rotary) (member-equal key (s260-direct-read-addresses tx)))
             (equal (s260-pin '("core" "rotary_rom" . "AD") pre)
                    (* 16 (s14-flat-address key)))))
  :hints (("Goal" :use
           ((:instance stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction
                       (addr key))
            (:instance s260-rotary-address-is-the-recorded-primitive-port
                       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-flat-read-port eq (:e assoc-equal) (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-only-the-fetch-clock-reads-the-rotary-rom
  (b* ((q (s260-saved-cursor prior fixed)) (age (acl2::tp-get :age s))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre)
                  (implies (equal age 0)
                           (s14-uses-bank (cddr (s260-address-instruction (nth 2 q))) :rotary)))
             (equal (s260-pin '("core" "rotary_rom" . "CE") snap)
                    (if (equal age 0) 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-rotary-enable-follows-the-running-site-and-age
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
           :in-theory (union-theories '(s260-core-matches-running-model s14-b (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-rotary-fetch-and-wait-are-the-first-two-aligned-source-clocks
  (b* (((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       (pre1 (mv-nth 1 (s260-service-rise s1 (list 1 wait-rx) fixed)))
       (snap0 (mv-nth 1 (s260-instrumented-rise prior (list 1 fetch-rx) fixed)))
       (snap1 (mv-nth 1 (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0) (s260-compute-edge-permitted-p pre0)
                  (s260-compute-edge-permitted-p pre1) (not (s260-reference-cancel-p s))
                  (s14-uses-bank (cddr (s260-address-instruction (nth 2 q))) :rotary))
             (and (equal (s260-pin '("core" "rotary_rom" . "CE") snap0) 1)
                  (equal (s260-pin '("core" "rotary_rom" . "CE") snap1) 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-synchronized-intake-clock (rx fetch-rx))
                 (:instance s260-only-the-fetch-clock-reads-the-rotary-rom (rx fetch-rx))
                 (:instance s260-only-the-fetch-clock-reads-the-rotary-rom (rx wait-rx)
                   (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)))
                   (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
           :in-theory (union-theories '((:e natp) (:e <) (:e equal) (:e binary-+) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-a-rotary-argument-in-the-instruction-implies-a-rotary-fetch
  (implies (and (natp index) (< index (len args))
                (eq (s14-read-bank (nth index args)) :rotary))
           (s14-uses-bank args :rotary))
  :hints (("Goal" :induct (nth index args)
           :in-theory (e/d (nth s14-uses-bank) (s14-read-bank)))))

(defthmd s260-rotary-reads-have-a-structured-operand
  (implies (equal (s14-read-bank arg) :rotary) (consp arg))
  :hints (("Goal" :in-theory (enable s14-read-bank))))

(defthmd s260-the-live-rotary-selector-requests-the-transaction-coefficient
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (i (nth 4 q)) (pos (nth 8 q))
       (index (s260-rotary-argument-position pc))
       (tx (acl2::m5d-inflight rom s)) (key (s260-rotary-key pc i pos)))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (s260-rotary-product-site-p pc) (natp i) (natp pos)
                  (not (member-equal (car tx) '(:embed :lut))))
             (and (equal (nth index (cadr tx))
                         (list key (acl2::tp-read key (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))
                  (eq (s14-read-bank key) :rotary)
                  (member-equal key (s260-direct-read-addresses tx))
                  (s14-uses-bank (cddr (s260-address-instruction pc)) :rotary))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
                 (:instance s260-the-rotary-instruction-selects-its-cosine-or-sine-address
                  (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
                  (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
                  (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))))
                 (:instance s260-read-bank-survives-address-resolution
                  (arg (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed))
                          (s260-rotary-argument-position (nth 2 (s260-saved-cursor prior fixed)))))
                  (idx (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed))
                          (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed))
                          (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed)))))
                 (:instance s260-a-rotary-argument-in-the-instruction-implies-a-rotary-fetch
                  (index (s260-rotary-argument-position (nth 2 (s260-saved-cursor prior fixed))))
                  (args (cddr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))))
                 (:instance s260-resolved-key-is-in-the-list-of-read-addresses
                  (index (s260-rotary-argument-position (nth 2 (s260-saved-cursor prior fixed))))
                  (pairs (cadr (acl2::m5d-inflight rom s)))
                  (key (s260-rotary-key (nth 2 (s260-saved-cursor prior fixed))
                         (nth 4 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed))))))
           :in-theory (union-theories
                       '(s260-source-operand-template s260-site-transaction-for-cursor
                         s260-model-transaction-at-source-site acl2::tp-transaction
                         s260-resolving-a-rom-operand-pairs-the-address-with-its-model-value
                         s260-operand-list-keeps-length s260-direct-read-addresses s260-rotary-reads-have-a-structured-operand
                         (:e bitp) (:e consp) (:e equal) member-equal eq eql car-cons cdr-cons)
                       (theory 'minimal-theory)))))

(defthmd s260-live-rotary-position-and-frequency-fit
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q)) (i (nth 4 q)) (pos (nth 8 q)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (and (natp i) (natp pos) (< pos 128) (natp (mod i 4)) (< (mod i 4) 4)
                  (natp (s14-flat-address (s260-rotary-key pc i pos)))
                  (< (s14-flat-address (s260-rotary-key pc i pos)) 1024))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-rotary-frequency-and-position-fit-the-trained-image
                  (pc (nth 2 (s260-saved-cursor prior fixed)))
                  (i (nth 4 (s260-saved-cursor prior fixed)))
                  (pos (nth 8 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model s14-progress-domain
                       s260-progress-vector-fields unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                       (theory 'minimal-theory)))))

(defthmd s260-a-live-rotary-pc-selects-a-product
  (implies (and (s260-core-matches-running-model prior fixed s rom)
                (s260-rotary-product-site-p (nth 2 (s260-saved-cursor prior fixed))))
           (and (s260-product-transaction-p (acl2::m5d-inflight rom s))
                (not (member-equal (car (acl2::m5d-inflight rom s)) '(:embed :lut)))))
  :hints (("Goal" :use (s260-aligned-transaction-has-the-current-source-operation)
           :cases ((equal (nth 2 (s260-saved-cursor prior fixed)) 22)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 23)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 24)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 25)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 30)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 31)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 32)
                   (equal (nth 2 (s260-saved-cursor prior fixed)) 33))
           :in-theory (union-theories '(s260-rotary-product-site-p member-equal s260-product-transaction-p
                      (:e s260-address-instruction) (:e car) (:e equal) (:e consp))
                     (theory 'minimal-theory)))))

(defthmd s260-the-rotary-key-identifies-its-signed16-table-word
  (b* ((key (s260-rotary-key pc i pos))
       (word (nth (s14-flat-address key) (s260-trained-rom-words :rotary))))
    (implies (and (natp i) (natp pos) (< pos 128))
             (and (signed-byte-p 16 word)
                  (equal word (acl2::tp-read key ram (s260-trained-tensors) tape)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-rotary-frequency-and-position-fit-the-trained-image
                 (:instance s260-the-rotary-table-word-is-its-reference-signed16-value
                  (bank (if (member-equal pc '(22 25 30 33)) :cos :sin)) (lane (mod i 4))))
           :in-theory (union-theories '(s260-rotary-key (:e member-equal) (:e equal) (:e natp))
                                     (theory 'minimal-theory)))))

(defthmd s260-the-running-rotary-port-delivers-the-selected-coefficient-at-issue
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s))
       (arg (nth (s260-rotary-argument-position pc) (cadr tx)))
       (value (cadr arg)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0) (s260-rotary-product-site-p pc)
                  (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
                  (not (s260-reference-cancel-p s)))
             (and (signed-byte-p 16 value)
                  (equal (s260-core-pin "cos_q" issue) (loghead 16 value))
                  (equal (s260-core-pin "sin_q" issue) (loghead 16 value)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-live-rotary-pc-selects-a-product (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-live-rotary-position-and-frequency-fit (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-the-live-rotary-selector-requests-the-transaction-coefficient (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-rotary-fetch-and-wait-are-the-first-two-aligned-source-clocks (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-the-running-rotary-address-selects-the-reference-operand
                  (rx fetch-rx) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))
                  (key (s260-rotary-key
                        (nth 2 (s260-saved-cursor prior (s260-source-configuration)))
                        (nth 4 (s260-saved-cursor prior (s260-source-configuration)))
                        (nth 8 (s260-saved-cursor prior (s260-source-configuration))))))
                 (:instance s260-the-rotary-key-identifies-its-signed16-table-word
                   (pc (nth 2 (s260-saved-cursor prior (s260-source-configuration))))
                   (i (nth 4 (s260-saved-cursor prior (s260-source-configuration))))
                   (pos (nth 8 (s260-saved-cursor prior (s260-source-configuration))))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
                 (:instance stories260k-rtl-the-trained-rotary-word-reaches-both-coefficient-inputs-after-one-idle-edge
                  (i (s14-flat-address
                      (s260-rotary-key
                       (nth 2 (s260-saved-cursor prior (s260-source-configuration)))
                       (nth 4 (s260-saved-cursor prior (s260-source-configuration)))
                       (nth 8 (s260-saved-cursor prior (s260-source-configuration))))))))
           :in-theory (union-theories '(s260-same-service-state car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-the-operand-environment-has-both-rotary-coefficient-ports
  (and (equal (svex-env-lookup "cos_q" (s260-operand-pin-env pre)) (s260-core-pin "cos_q" pre))
       (equal (svex-env-lookup "sin_q" (s260-operand-pin-env pre)) (s260-core-pin "sin_q" pre)))
  :hints (("Goal" :in-theory (enable s260-operand-pin-env s260-core-pin s260-pin
                            s260-port-values s260-operand-paths s260-operand-sources svex-env-lookup))))

(defthmd s260-a-rotary-operand-selects-the-sign-extended-coefficient
  (implies (and (eq (car arg) :rom) (eq (s14-read-bank arg) :rotary)
                (equal (s260-core-pin "cos_q" pre) word)
                (equal (s260-core-pin "sin_q" pre) word))
           (equal (svex-eval (s14-operand-expression arg) (s260-operand-pin-env pre))
                  (s260-signed-bus 16 word)))
  :hints (("Goal" :cases ((equal (cadr arg) :cos))
           :use ((:instance s260-signed-port-term-denotes-the-full-64-bit-argument
                  (width 16) (name (if (equal (cadr arg) :cos) "cos_q" "sin_q"))
                  (env (s260-operand-pin-env pre))))
           :in-theory (e/d (s14-read-bank s14-operand-expression
                           s260-the-operand-environment-has-both-rotary-coefficient-ports)
                          (svex-eval s260-operand-pin-env s260-signed-bus))
           :do-not-induct t)))

(defthmd s260-the-rotary-instructions-use-an-explicit-rom-operand
  (implies (s260-rotary-product-site-p pc)
           (equal (car (s260-source-operand-template pc (s260-rotary-argument-position pc))) :rom))
  :hints (("Goal" :cases ((equal pc 22) (equal pc 23) (equal pc 24) (equal pc 25)
                          (equal pc 30) (equal pc 31) (equal pc 32) (equal pc 33))
           :in-theory (union-theories '(s260-rotary-product-site-p s260-source-operand-template
                       s260-rotary-argument-position member-equal (:e s260-address-instruction)
                       (:e car) (:e cdr) (:e consp) (:e nth) (:e equal))
                       (theory 'minimal-theory)))))

(defthmd s260-the-rotary-coefficient-mux-drives-its-instruction-bus
  (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pc (s260-core-pin "pc" pre))
       (index (s260-rotary-argument-position pc)))
    (implies (and (bitp rx) (s260-rotary-product-site-p pc)
                  (equal (s260-core-pin "cos_q" pre) word)
                  (equal (s260-core-pin "sin_q" pre) word))
             (equal (nth index (s260-port-values (s260-operand-outputs) pre))
                    (s260-signed-bus 16 word))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx)))
                 (:instance s260-the-rotary-instructions-use-an-explicit-rom-operand
                  (pc (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-the-rotary-instruction-selects-its-cosine-or-sine-address
                  (pc (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
                  (i 0) (j 0) (k 0) (ell 0) (pos 0))
                 (:instance s260-one-position-in-the-decoded-argument-buses (n 4)
                  (index (s260-rotary-argument-position
                          (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                  (args (cddr (s260-address-instruction
                          (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
                  (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
                 (:instance s260-a-rotary-operand-selects-the-sign-extended-coefficient
                  (arg (s260-source-operand-template
                          (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
                          (s260-rotary-argument-position
                            (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
                  (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-source-operand-template s260-address-instruction s260-rotary-product-site-p
                                       s260-bit-pins-are-four-state member-equal s260-core-pin s260-pin
                                       (:e 4vec-p) (:e natp) (:e <) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-all-eight-rotary-products-receive-the-reference-coefficient-on-clock-three
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (m1 (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))
       (pc (nth 2 (s260-saved-cursor prior fixed)))
       (index (s260-rotary-argument-position pc))
       (arg (nth index (cadr (acl2::m5d-inflight rom s))))
       (word (nth index (s260-port-values (s260-operand-outputs) issue))))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0) (s260-rotary-product-site-p pc)
                  (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
                  (not (s260-reference-cancel-p s)) (not (s260-reference-cancel-p m1)))
             (and (signed-byte-p 16 (cadr arg))
                  (equal word (loghead 64 (cadr arg)))
                  (s260-fast-bus-denotes word arg))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-running-rotary-port-delivers-the-selected-coefficient-at-issue
                 (:instance s260-fetch-and-issue-share-the-instruction-and-index
                  (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
                 (:instance s260-the-rotary-coefficient-mux-drives-its-instruction-bus
                  (prior (mv-nth 0 (s260-service-rise
                           (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                           (list 1 wait-rx) (s260-source-configuration))))
                  (rx issue-rx) (fixed (s260-source-configuration))
                  (word (loghead 16
                          (cadr (nth (s260-rotary-argument-position
                                      (nth 2 (s260-saved-cursor prior (s260-source-configuration))))
                                     (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
                 (:instance s260-read-register-bits-encode-the-signed-argument
                   (width 16)
                   (value (cadr (nth (s260-rotary-argument-position
                                      (nth 2 (s260-saved-cursor prior (s260-source-configuration))))
                                     (cadr (acl2::m5d-inflight (s260-trained-tensors) s))))))
                 (:instance s260-64-bit-bus-decodes-the-signed-register-value
                   (width 16)
                   (value (cadr (nth (s260-rotary-argument-position
                                      (nth 2 (s260-saved-cursor prior (s260-source-configuration))))
                                     (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
           :in-theory (union-theories '(s260-fast-bus-denotes s260-signed-word-already-fits s260-64-bit-bus-decodes-the-signed-register-value (:type-prescription acl2::loghead-type) bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e expt) (:e posp))
                                     (theory 'minimal-theory))))
  :rule-classes nil)
