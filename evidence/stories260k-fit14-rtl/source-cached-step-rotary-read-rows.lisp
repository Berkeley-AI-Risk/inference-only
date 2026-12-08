(in-package "SV")

(include-book "source-cached-step-commit-invariants" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reached-rotary-operands" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; The observed rotary table fetch is the coefficient in the active transaction.

(defun s260-rotary-source-reads-checked-p (n)
  (if (zp n)
      t
    (let ((pc (1- n)))
      (and (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :rotary)
                (s260-rotary-product-site-p pc))
           (s260-rotary-source-reads-checked-p pc)))))

(defthmd s260-all-rotary-source-reads-are-at-checked-product-sites
  (s260-rotary-source-reads-checked-p 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-rotary-source-reads-checked-p))
                                             (theory 'minimal-theory)))))

(defthmd s260-checking-rotary-source-reads-covers-each-checked-pc
  (implies (and (s260-rotary-source-reads-checked-p n) (natp pc) (< pc (nfix n)))
           (iff (s14-uses-bank (cddr (s260-address-instruction pc)) :rotary)
                (s260-rotary-product-site-p pc)))
  :hints (("Goal" :induct (s260-rotary-source-reads-checked-p n)
           :in-theory (union-theories '(s260-rotary-source-reads-checked-p natp nfix zp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-rotary-source-reads-checked-p natp nfix zp)
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-rotary-fetch-gate-follows-the-reference-site-and-age
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (service (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-pin '("core" "rotary_rom" . "CE") pre)
                    (if (and (equal (acl2::tp-get :age s) 0) (s260-rotary-product-site-p pc))
                        1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-source-rotary-enable-follows-the-running-site-and-age
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                 s260-all-rotary-source-reads-are-at-checked-product-sites
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-checking-rotary-source-reads-covers-each-checked-pc
                   (n 104) (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model s14-b (:e nfix) (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-rotary-fetch-address-decodes-to-the-reference-key
  (b* ((q (s260-saved-cursor prior fixed))
       (pc (nth 2 q)) (i (nth 4 q)) (pos (nth 8 q))
       (key (s260-rotary-key pc i pos))
       (addr (s14-flat-address key))
       (rom (s260-trained-tensors))
       (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-rotary-product-site-p pc))
             (and (natp addr) (< addr 1024)
                  (equal (s260-pin '("core" "rotary_rom" . "AD") pre) (* 16 addr))
                  (equal (s260-address-from-pins :rotary addr) key)
                  (equal (s260-model-at-bus-address :rotary addr)
                         (cadr (nth (s260-rotary-argument-position pc)
                                    (cadr (acl2::m5d-inflight rom s))))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-live-rotary-position-and-frequency-fit (rom (s260-trained-tensors)))
                 (:instance s260-a-live-rotary-pc-selects-a-product (rom (s260-trained-tensors)))
                 (:instance s260-the-live-rotary-selector-requests-the-transaction-coefficient
                   (rom (s260-trained-tensors)))
                 (:instance s260-the-running-rotary-address-selects-the-reference-operand
                   (rom (s260-trained-tensors))
                   (key (s260-rotary-key (nth 2 (s260-saved-cursor prior fixed))
                           (nth 4 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed)))))
                 (:instance s260-the-trained-rotary-address-packs-the-role-position-and-frequency
                   (bank (if (member-equal (nth 2 (s260-saved-cursor prior fixed)) '(22 25 30 33)) :cos :sin))
                   (pos (nth 8 (s260-saved-cursor prior fixed))) (lane (mod (nth 4 (s260-saved-cursor prior fixed)) 4)))
                 (:instance s260-rom-address-ignores-the-ram-and-tape
                   (rom (s260-trained-tensors)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))
                   (key (s260-rotary-key (nth 2 (s260-saved-cursor prior fixed))
                           (nth 4 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed))))))
           :in-theory (union-theories '(s260-rotary-key s260-model-at-bus-address
                                        member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-rotary-fetch-reports-the-reference-transaction-word
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (a (s260-pin '("core" "rotary_rom" . "AD") pre))
       (en (s260-pin '("core" "rotary_rom" . "CE") pre))
       (pair (nth (s260-rotary-argument-position pc) (cadr (acl2::m5d-inflight rom s)))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-observed-lane en :rotary
                      (s260-address-from-pins :rotary (if (natp a) (logtail 4 a) :unobserved))
                      (s260-pin-word (s260-pin '("core" "rotary_rom" . "DO") post) 16 t))
                    (and (equal (acl2::tp-get :age s) 0) (s260-rotary-product-site-p pc)
                         (list (list :rotary (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-aligned-rotary-fetch-gate-follows-the-reference-site-and-age
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-aligned-rotary-fetch-address-decodes-to-the-reference-key
                   (fixed (s260-source-configuration)))
                 (:instance s260-live-rotary-position-and-frequency-fit
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-a-live-rotary-pc-selects-a-product
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-the-live-rotary-selector-requests-the-transaction-coefficient
                   (rom (s260-trained-tensors)) (fixed (s260-source-configuration)))
                 (:instance s260-rotary-observed-rom-row
                   (pins (list 1 rx))
                   (i (s14-flat-address (s260-rotary-key
                         (nth 2 (s260-saved-cursor prior (s260-source-configuration)))
                         (nth 4 (s260-saved-cursor prior (s260-source-configuration)))
                         (nth 8 (s260-saved-cursor prior (s260-source-configuration))))))))
           :in-theory (union-theories '(s260-reference-rom-row s260-bit-pins-are-four-state
                                        (:e bitp) (:e 4vec-p) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-cached-rotary-read-row-matches-the-reference
  (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (q (s260-saved-cursor before fixed)) (pc (nth 2 q))
       (a (s260-pin '("core" "rotary_rom" . "AD") pre))
       (en (s260-pin '("core" "rotary_rom" . "CE") pre))
       (pair (nth (s260-rotary-argument-position pc) (cadr (acl2::m5d-inflight rom s)))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running))
             (equal (s260-observed-lane en :rotary
                      (s260-address-from-pins :rotary (if (natp a) (logtail 4 a) :unobserved))
                      (s260-pin-word (s260-pin '("core" "rotary_rom" . "DO") post) 16 t))
                    (and (equal (acl2::tp-get :age s) 0) (s260-rotary-product-site-p pc)
                         (list (list :rotary (car pair) (cadr pair)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-an-aligned-rotary-fetch-reports-the-reference-transaction-word
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (rx finish-rx)
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
