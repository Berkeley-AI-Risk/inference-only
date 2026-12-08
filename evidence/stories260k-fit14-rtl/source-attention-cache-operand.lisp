(in-package "SV")

(include-book "source-cache-fetch-issue" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-stored-operand-delivery" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Derive the physical fetch and wait from the running reference. Trace
; the resulting signed cache operand to argument two at both attention sites.

(defthmd s260-sampled-cache-read-enable-and-address-follow-the-transaction
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (and (equal (s260-core-pin (s260-cache-read-enable-pin bank) snap)
                         (s14-b (and (equal (acl2::tp-get :age s) 0) rd)))
                  (implies rd (equal (s260-core-pin (s260-cache-read-address-pin bank) snap)
                                      (s14-flat-address rd))))))
  :hints (("Goal" :use stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
           :in-theory (union-theories
             '(s260-cache-bank-enable-paths s260-cache-bank-address-paths s260-child-paths
               s260-port-values s260-core-pin s260-pin car-cons cdr-cons atom endp binary-append)
             (theory 'minimal-theory)))))

(defthmd s260-cache-address-has-a-cache-bank-and-is-nonempty
  (implies (s260-cache-address-p addr)
           (and (consp addr) (member-equal (car addr) '(:kc :vc))))
  :hints (("Goal" :in-theory (enable s260-cache-address-p))))

(defthmd s260-a-reached-cache-fetch-and-wait-follow-the-reference
  (b* (((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       (pre1 (mv-nth 1 (s260-service-rise s1 (list 1 wait-rx) fixed)))
       (fetch (mv-nth 1 (s260-instrumented-rise prior (list 1 fetch-rx) fixed)))
       (wait (mv-nth 1 (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
       (tx (acl2::m5d-inflight rom s)) (bank (car addr)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-cache-address-p addr)
                  (equal addr (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
                  (s260-core-matches-running-model prior fixed s rom)
                  (equal (acl2::tp-get :age s) 0) (s260-compute-edge-permitted-p pre0)
                  (s260-compute-edge-permitted-p pre1) (not (s260-reference-cancel-p s)))
             (s260-cache-fetch-and-wait-p addr fetch wait)))
  :hints (("Goal" :do-not '(preprocess) :use
            (s260-cache-address-has-a-cache-bank-and-is-nonempty
             (:instance s260-cache-key-plane-and-offset-are-implemented (plane 0))
             (:instance s260-synchronized-intake-clock (rx fetch-rx))
             (:instance s260-sampled-cache-read-enable-and-address-follow-the-transaction
              (bank (car addr)) (rx fetch-rx))
             (:instance s260-sampled-cache-read-enable-and-address-follow-the-transaction
              (bank (car addr)) (rx wait-rx)
              (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)))
              (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s))))
             (:instance stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
              (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (plane 0) (rx fetch-rx))
             (:instance stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
              (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (plane 0) (rx wait-rx)
              (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) fixed)))
              (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge rom s)))))
           :in-theory (union-theories
             '(s260-cache-fetch-and-wait-p s260-cache-key-plane s14-b
               (:e natp) (:e <) (:e equal) (:e binary-+) car-cons cdr-cons)
             (theory 'minimal-theory)))))


(defthmd s260-issue-environment-looks-up-the-source-cache-word
  (implies (member-equal bank '(:kc :vc))
           (equal (svex-env-lookup (s260-kv-word-output bank) (s260-operand-pin-env snap))
                  (s260-core-pin (s260-kv-word-output bank) snap)))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (enable s260-kv-word-output s260-operand-pin-env s260-core-pin s260-pin
                              s260-port-values s260-operand-paths s260-operand-sources svex-env-lookup))))

(defthmd s260-cache-argument-decoding-sign-extends-the-assembled-word
  (implies (and (consp arg) (member-equal (car arg) '(:kc :vc)))
           (equal (svex-eval (s14-operand-expression arg) (s260-operand-pin-env snap))
                  (s260-signed-bus 16 (s260-core-pin (s260-kv-word-output (car arg)) snap))))
  :hints (("Goal" :cases ((eq (car arg) :kc)) :use
            ((:instance s260-issue-environment-looks-up-the-source-cache-word (bank (car arg)))
             (:instance s260-signed-port-term-denotes-the-full-64-bit-argument (width 16)
               (name (s260-kv-word-output (car arg))) (env (s260-operand-pin-env snap))))
           :in-theory (union-theories
             '(s260-kv-word-output s14-operand-expression s14-read-bank s260-operand-port-row-fields
               member-equal eq eql (:e integerp) (:e consp) (:e assoc-equal) (:e equal)
               (:e stringp) (:e posp) (:e car) (:e cdr) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-the-two-cache-product-sites-select-cache-argument-two
  (implies (or (equal pc 43) (equal pc 51))
           (and (equal (car (nth 2 (cddr (s260-address-instruction pc)))) (if (equal pc 43) :kc :vc))
                (consp (nth 2 (cddr (s260-address-instruction pc))))
                (< 2 (len (cddr (s260-address-instruction pc))))))
  :hints (("Goal" :in-theory (union-theories
            '((:e s260-address-instruction) (:e nth) (:e len) (:e consp) (:e equal) (:e <) (:e car) (:e cdr))
            (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-two-attention-products-sign-extend-their-cache-word-onto-argument-two
  (b* ((pins (list 1 rx))
       (pre (mv-nth 1 (s260-service-rise prior pins fixed)))
       (snap (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (pc (s260-core-pin "pc" pre)) (bank (if (equal pc 43) :kc :vc)))
    (implies (and (bitp rx) (or (equal pc 43) (equal pc 51)))
             (equal (nth 2 (s260-port-values (s260-operand-outputs) pre))
                    (s260-signed-bus 16 (s260-core-pin (s260-kv-word-output bank) snap)))))
  :hints (("Goal" :cases ((equal (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) 43))
           :use
            ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx)))
             (:instance s260-same-command-contact (pins (list 1 rx)) (path '("core" . "kc_q")))
             (:instance s260-same-command-contact (pins (list 1 rx)) (path '("core" . "vc_q")))
             (:instance s260-the-two-cache-product-sites-select-cache-argument-two
              (pc (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
             (:instance s260-one-position-in-the-decoded-argument-buses
              (index 2) (n 4)
              (args (cddr (s260-address-instruction (s260-core-pin "pc"
                          (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))
              (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
             (:instance s260-cache-argument-decoding-sign-extends-the-assembled-word
              (arg (nth 2 (cddr (s260-address-instruction (s260-core-pin "pc"
                           (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))))
              (snap (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories
             '(s260-address-instruction s260-kv-word-output s260-core-pin s260-pin
               s260-bit-pins-are-four-state member-equal (:e member-equal) (:e len)
               (:e s260-original-name-p) (:e nth) (:e natp) (:e <) (:e bitp) (:e 4vec-p)
               (:e equal) (:e car) (:e cdr) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-attention-cache-argument-is-the-signed-reference-word-after-a-correct-store
  (b* ((fixed (s260-source-configuration))
       (prior (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom initial-model))
       ((mv s1 pre0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 pre1 &) (s260-service-rise s1 (list 1 wait-rx) fixed))
       (pre2 (mv-nth 1 (s260-service-rise s2 (list 1 issue-rx) fixed)))
       (pc (s260-core-pin "pc" pre2))
       (tx (acl2::m5d-inflight rom model))
       (value (acl2::tp-read addr (acl2::tp-get :ram model) nil nil)))
    (implies (and (acl2::tp-pins-p pins) (s260-cache-address-p addr)
                  (s260-core-matches-running-model initial fixed initial-model rom)
                  (s260-compute-segment-p pins initial fixed) (s260-model-without-cancel pins edge rom initial-model)
                  (s260-retired-results-agree pins initial fixed edge rom initial-model)
                  (s260-reference-cache-key-written-p addr pins edge rom initial-model)
                  (s260-core-matches-running-model prior fixed model rom) (equal (acl2::tp-get :age model) 0)
                  (equal addr (s260-first-ordinary-read (car addr) (s260-direct-read-addresses tx)))
                  (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (not (s260-reference-cancel-p model))
                  (s260-compute-edge-permitted-p pre0) (s260-compute-edge-permitted-p pre1)
                  (or (equal pc 43) (equal pc 51)) (equal (car addr) (if (equal pc 43) :kc :vc))
                  (signed-byte-p 16 value))
             (equal (nth 2 (s260-port-values (s260-operand-outputs) pre2)) (loghead 64 value))))
  :hints (("Goal" :do-not '(preprocess) :use
            (stories260k-rtl-fetching-a-correctly-retired-cache-key-supplies-the-reference-operand-word
             (:instance s260-a-reached-cache-fetch-and-wait-follow-the-reference
               (prior (s260-state-after-pins pins initial (s260-source-configuration)))
               (s (s260-reference-after-pins pins edge rom initial-model))
               (fixed (s260-source-configuration)))
             (:instance stories260k-rtl-the-two-attention-products-sign-extend-their-cache-word-onto-argument-two
               (prior (mv-nth 0 (s260-service-rise
                                (mv-nth 0 (s260-service-rise
                                           (s260-state-after-pins pins initial (s260-source-configuration))
                                           (list 1 fetch-rx) (s260-source-configuration)))
                                (list 1 wait-rx) (s260-source-configuration))))
               (fixed (s260-source-configuration)) (rx issue-rx))
             (:instance s260-read-register-bits-encode-the-signed-argument
               (width 16)
               (value (acl2::tp-read addr (acl2::tp-get :ram (s260-reference-after-pins pins edge rom initial-model)) nil nil))))
           :in-theory (union-theories
             '(s260-cache-issue-sample s260-cache-model-word s260-same-service-state acl2::logext-identity
               (:e equal) (:e posp) (:e binary-+) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defund s260-attention-cache-key (pc i j k ell)
  (list (if (equal pc 43) :kc :vc) (nfix ell) (nfix j) (acl2::tp-index '(acl2::kvcoord acl2::i acl2::k)
                                                (s260-reference-index-env i j k ell 0))))

(defthmd s260-attention-products-resolve-their-cache-key-from-head-time-coordinate-and-layer
  (b* ((tx (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape))
       (key (s260-attention-cache-key pc i j k ell)))
    (implies (or (equal pc 43) (equal pc 51))
             (and (equal (car tx) :mac)
                  (equal (nth 2 (cadr tx)) (list key (acl2::tp-read key ram rom tape)))
                  (equal (s260-first-ordinary-read (car key) (s260-direct-read-addresses tx)) key))))
  :hints (("Goal" :cases ((equal pc 43))
           :in-theory (e/d (s260-attention-cache-key s260-model-transaction-at-source-site
                            acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index
                            acl2::tp-get s260-reference-index-env s260-direct-read-addresses
                            s260-first-ordinary-read s260-address-instruction)
                           (acl2::tp-read acl2::tp-value floor mod))
           :do-not-induct t)))

(defthmd s260-live-source-attention-products-select-the-resolved-cache-key
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q)))
       (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)) (tx (acl2::m5d-inflight rom s)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (or (equal pc 43) (equal pc 51)))
             (and (equal (car tx) :mac)
                  (equal (nth 2 (cadr tx)) (list key (acl2::tp-read key ram rom tape)))
                  (equal (s260-first-ordinary-read (car key) (s260-direct-read-addresses tx)) key))))
  :hints (("Goal" :use
            (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
             (:instance s260-attention-products-resolve-their-cache-key-from-head-time-coordinate-and-layer
              (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
              (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
              (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
              (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
           :in-theory (union-theories
             '(s260-site-transaction-for-cursor s260-core-matches-running-model)
             (theory 'minimal-theory)))))
