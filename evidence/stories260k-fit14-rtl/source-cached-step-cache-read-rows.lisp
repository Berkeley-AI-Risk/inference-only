(in-package "SV")

(include-book "source-cached-step-local-read-rows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-attention-cache-argument" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover the read contacts on each physical cache plane.

(defthmd s260-cache-plane-read-contact-values
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (prefix (s260-plane-path (s260-kv-memory-unit bank) half plane))
       ((list re &) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list ra &) (s260-port-values (s260-cache-bank-address-paths bank) pre)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-port-values (s260-child-paths prefix '("CEB" "ADB")) pre)
                    (list (s260-half-qualified-cache-enable re ra half)
                          (4vec-zero-ext 14 ra)))))
  :hints (("Goal" :cases ((equal bank :kc)) :do-not '(preprocess)
           :use (stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
                 (:instance s260-named-plane-of-either-cache-half-is-checked (i plane))
                 (:instance s260-measured-cache-plane-inputs-denote
                   (pins (list 1 rx))
                   (prefix (s260-plane-path (s260-kv-memory-unit bank) half plane))))
           :in-theory (union-theories '(s260-expected-cache-plane-inputs s260-plane-path
                         s260-cache-plane-gate-inputs s260-kv-memory-unit
                         s260-cache-bank-enable-paths s260-cache-bank-address-paths
                         s260-cache-read-enable-pin s260-cache-write-enable-pin s260-kv-field
                         s260-child-paths s260-port-values s260-pin s260-core-pin s260-run-nth-cons nfix natp member-equal
                         (:e s260-cache-read-address-pin) (:e s260-kv-field) (:e s260-kv-memory-unit)
                         (:e zp) (:e binary-+) (:e nth)
                         (:e consp) (:e equal) (:e cons) (:e append) car-cons cdr-cons cons-equal
                         binary-append endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-cache-read-field-paths-use-observer-order
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank"))
                (member-equal field '("CEB" "ADB")) (bitp half))
           (equal (s260-cache-plane-field-paths 16 0 unit half field)
                  (s260-bank-plane-ports 16 unit half (list field))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0))
           :in-theory (union-theories '(member-equal bitp (:e s260-cache-plane-field-paths)
                                        (:e s260-bank-plane-ports) (:e equal) (:e cons) (:e consp)
                                        car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-released-cache-read-contacts-in-observer-order
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (unit (s260-kv-memory-unit bank))
       ((list re &) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list ra &) (s260-port-values (s260-cache-bank-address-paths bank) pre)))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (natp start) (<= (+ start (nfix count)) 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (and (equal (s260-port-values (s260-cache-plane-field-paths count start unit half "CEB") pre)
                         (repeat (nfix count) (s260-half-qualified-cache-enable re ra half)))
                  (equal (s260-port-values (s260-cache-plane-field-paths count start unit half "ADB") pre)
                         (repeat (nfix count) (4vec-zero-ext 14 ra))))))
  :hints (("Goal" :induct (s260-cache-plane-field-paths count start (s260-kv-memory-unit bank) half "CEB")
           :in-theory (union-theories '(s260-cache-plane-field-paths zp nfix natp)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-cache-plane-read-contact-values (plane start)))
           :in-theory (union-theories '(s260-cache-plane-field-paths
                         s260-child-paths s260-port-values repeat nfix natp zp
                         (:e cons) (:e consp) (:e equal) car-cons cdr-cons cons-equal endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :in-theory (union-theories '(s260-cache-plane-field-paths
                          repeat s260-port-values nfix zp endp atom)
                                      (theory 'minimal-theory)))))

; Decode the observed half-row and match its gate and logical address.

(defthmd s260-cache-read-half-row-decodes-the-measured-ports
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (unit (s260-kv-memory-unit bank))
       ((list re &) (s260-port-values (s260-cache-bank-enable-paths bank) pre))
       ((list ra &) (s260-port-values (s260-cache-bank-address-paths bank) pre))
       (local-address (4vec-zero-ext 14 ra))
       (word (s260-bit-plane-word
              (s260-port-values (s260-bank-plane-ports 16 unit half '("DO")) post))))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-kv-half-row bank unit half nil pre post)
                    (s260-observed-lane (s260-half-qualified-cache-enable re ra half)
                      bank
                      (s260-address-from-pins bank
                        (if (and (natp local-address) (< local-address 16384))
                            (+ local-address (* 16384 half))
                          :unobserved))
                      (if (natp word) (logext 16 word) :unobserved)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-released-cache-read-contacts-in-observer-order (count 16) (start 0))
                 (:instance s260-cache-read-field-paths-use-observer-order
                   (unit (s260-kv-memory-unit bank)) (field "CEB"))
                 (:instance s260-cache-read-field-paths-use-observer-order
                   (unit (s260-kv-memory-unit bank)) (field "ADB")))
           :in-theory (union-theories '(s260-kv-half-row s260-kv-memory-unit
                         s260-cache-write-half-qualifier-is-a-bit
                         s260-common-cache-enable-is-the-uniform-bit
                         s260-common-cache-address-is-the-uniform-address
                         member-equal (:e nfix) (:e natp) (:e equal) (:e binary-+) (:e consp)
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-the-reached-cache-read-address-is-an-in-range-model-key
  (b* ((tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (bitp rx) (member-equal bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom)
                  rd)
             (and (s260-cache-address-p rd)
                  (equal (car rd) bank)
                  (unsigned-byte-p 15 (s14-flat-address rd)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-selected-read-is-a-member
                   (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
                 (:instance s260-live-reference-cache-keys-are-in-range
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
                 (:instance s260-in-range-cache-address-fits-the-physical-address-pins
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses (acl2::m5d-inflight rom s))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-running-cache-read-half-row-has-the-exact-reference-gate-and-key
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (unit (s260-kv-memory-unit bank))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
       (word (s260-bit-plane-word
              (s260-port-values (s260-bank-plane-ports 16 unit half '("DO")) post))))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc)) (bitp half)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-kv-half-row bank unit half nil pre post)
                    (and (equal (acl2::tp-get :age s) 0)
                         rd
                         (equal half (4vec-part-select 14 1 (s14-flat-address rd)))
                         (list (list bank rd (if (natp word) (logext 16 word) :unobserved)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-read-half-row-decodes-the-measured-ports
                 stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
                 s260-the-reached-cache-read-address-is-an-in-range-model-key
                 (:instance s260-cache-write-logical-address-round-trip
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
                 (:instance s260-any-known-physical-cache-address-has-a-binary-local-address
                   (a (s14-flat-address (s260-first-ordinary-read bank
                                         (s260-direct-read-addresses (acl2::m5d-inflight rom s))))))
                 (:instance s260-cache-write-local-address-and-half-reconstruct-the-pin-address
                   (address (s14-flat-address (s260-first-ordinary-read bank
                                               (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))))
           :in-theory (union-theories '(s260-half-qualified-cache-enable s260-observed-lane
                         s14-b bitp eq eql member-equal
                         (:e posp) (:e nfix) (:e <) (:e equal) (:e expt)
                         (:type-prescription acl2::loghead-type)
                         car-cons cdr-cons endp atom unsigned-byte-p integer-range-p natp)
                                      (theory 'minimal-theory)))))

; Assemble the fetched word from the sixteen registered read bits.

(defthmd s260-an-enabled-cache-fetch-observes-the-reference-bit-on-the-high-sample
  (b* ((fixed (s260-source-configuration))
       ((mv & before after) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       (bank (car addr))
       (prefix (s260-cache-key-plane addr plane)))
    (implies (and (bitp fetch-rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-plane-bank-controls-in-range prefix before)
                  (s260-cache-key-bit-agrees addr plane prior model)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) before) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) before) (s14-flat-address addr)))
             (equal (s260-cache-read-port-bit prefix after)
                    (s260-reference-cache-bit addr plane model))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-key-plane-and-offset-are-implemented
                 (:instance stories260k-rtl-a-qualified-cache-fetch-returns-the-selected-stored-bit-on-the-next-clock
                   (sample-rx 1))
                 (:instance s260-each-cache-plane-ram-and-output-carry-to-the-next-released-sample
                   (prefix (s260-cache-key-plane addr plane)) (pins (list 1 fetch-rx)) (rx 1)
                   (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-cache-key-bit-agrees s260-cache-read-port-bit)
                                      (theory 'minimal-theory)))))

(defund s260-cache-observer-read-witness (addr prior model fetch-rx)
  (b* ((fixed (s260-source-configuration))
       ((mv & & post) (s260-instrumented-rise prior (list 1 fetch-rx) fixed)))
    (s260-first-cache-plane-with-different-bit
      16 0 (s260-kv-memory-unit (car addr))
      (4vec-part-select 14 1 (s14-flat-address addr)) post
      (s260-cache-model-word addr model))))

(defthmd s260-cache-observer-read-witness-is-a-plane-index
  (b* ((probe (s260-cache-observer-read-witness addr prior model fetch-rx)))
    (implies probe
             (and (natp probe) (< probe 16))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
                   (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
                   (half (4vec-part-select 14 1 (s14-flat-address addr)))
                   (pre (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                   (word (s260-cache-model-word addr model))))
           :in-theory (union-theories '(s260-cache-observer-read-witness (:e natp) (:e nfix) (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-cache-observer-read-planes-assemble-the-addressed-reference-word
  (b* ((fixed (s260-source-configuration))
       ((mv & before after) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       (bank (car addr))
       (unit (s260-kv-memory-unit bank))
       (half (4vec-part-select 14 1 (s14-flat-address addr)))
       (probe (s260-cache-observer-read-witness addr prior model fetch-rx)))
    (implies (and (bitp fetch-rx) (s260-cache-address-p addr)
                  (implies probe
                    (and (s260-plane-bank-controls-in-range (s260-cache-key-plane addr probe) before)
                         (s260-cache-key-bit-agrees addr probe prior model)))
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) before) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) before) (s14-flat-address addr)))
             (equal (s260-bit-plane-word (s260-port-values
                       (s260-bank-plane-ports 16 unit half '("DO")) after))
                    (s260-cache-model-word addr model))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-an-enabled-cache-fetch-observes-the-reference-bit-on-the-high-sample
                   (plane (s260-first-cache-plane-with-different-bit
                            16 0 (s260-kv-memory-unit (car addr)) (4vec-part-select 14 1 (s14-flat-address addr))
                            (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))
                            (s260-cache-model-word addr model))))
                 (:instance s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
                   (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
                   (half (4vec-part-select 14 1 (s14-flat-address addr)))
                   (pre (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
                   (word (s260-cache-model-word addr model)))
                 (:instance s260-reading-the-cache-plane-low-bits-does-not-change-the-observed-word
                   (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
                   (half (4vec-part-select 14 1 (s14-flat-address addr)))
                   (pre (mv-nth 2 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))))
                 (:instance s260-binary-plane-bits-reconstruct-the-observed-word
                   (n 16) (start 0) (word (s260-cache-model-word addr model)))
                 (:instance s260-sequential-cache-plane-paths-are-in-observer-order
                   (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr))))
                 s260-in-range-cache-address-fits-the-physical-address-pins
                 (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
                   (a (s14-flat-address addr)) (b (s14-flat-address addr))))
           :in-theory (union-theories '(s260-cache-model-word s260-cache-observer-read-witness
                                        s260-reference-cache-bit-uses-the-low-sixteen-bits-of-the-model-word
                                        s260-cache-address-p s260-cache-key-plane s260-kv-memory-unit
                                        acl2::loghead-identity acl2::ifix-when-integerp
                                        (:type-prescription acl2::loghead-type)
                                        bitops::logtail-of-0-i bitops::unsigned-byte-p-of-loghead
                                        member-equal (:e nfix) (:e natp) (:e equal) (:e bitp) (:e binary-+)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

; Establish the reference cache operand and show that each addressed bit agrees.

(defun s260-cache-source-read-sites-p (n)
  (if (zp n)
      t
    (b* ((pc (1- n)) (args (cddr (s260-address-instruction pc))))
      (and (iff (s14-uses-bank args :kc) (equal pc 43))
           (iff (s14-uses-bank args :vc) (equal pc 51))
           (s260-cache-source-read-sites-p pc)))))

(defthmd s260-only-two-checked-instruction-sites-read-cache-banks
  (s260-cache-source-read-sites-p 104)
  :hints (("Goal" :in-theory (union-theories '((:e s260-cache-source-read-sites-p))
                                             (theory 'minimal-theory)))))

(defthmd s260-source-cache-read-pc-follows-from-checked-sites
  (implies (and (s260-cache-source-read-sites-p n)
                (natp pc) (< pc (nfix n)) (member-equal bank '(:kc :vc)))
           (iff (s14-uses-bank (cddr (s260-address-instruction pc)) bank)
                (equal pc (if (equal bank :kc) 43 51))))
  :hints (("Goal" :induct (s260-cache-source-read-sites-p n)
           :in-theory (union-theories '(s260-cache-source-read-sites-p nfix natp zp
                                        member-equal (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((equal pc (1- n)))
           :in-theory (union-theories '(s260-cache-source-read-sites-p nfix natp zp
                                        member-equal (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-cache-read-is-the-corresponding-attention-site
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (member-equal bank '(:kc :vc)))
             (iff rd (equal pc (if (equal bank :kc) 43 51)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cache-transaction-read-and-write-banks
                 s260-only-two-checked-instruction-sites-read-cache-banks
                 (:instance s260-current-reference-instruction-is-the-source-site
                   (q (s260-saved-cursor prior fixed)))
                 (:instance s260-running-register-limits-for-bank-strobes
                   (q (s260-saved-cursor prior fixed)))
                 (:instance s260-source-cache-read-pc-follows-from-checked-sites
                   (n 104) (pc (nth 2 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model (:e nfix))
                                      (theory 'minimal-theory)))))

(defthmd s260-an-aligned-bank-fetch-is-the-reference-cache-operand
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (member-equal bank '(:kc :vc)) rd)
             (and (or (equal pc 43) (equal pc 51))
                  (equal (car rd) bank)
                  (equal rd (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q)))
                  (equal (cadr (nth 2 (cadr tx)))
                         (acl2::tp-read rd (acl2::tp-get :ram s) nil nil)))))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal bank :kc))
           :use (s260-an-aligned-cache-read-is-the-corresponding-attention-site
                 s260-a-reached-attention-product-reads-an-in-range-key-in-its-cache-bank)
           :in-theory (union-theories '(member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-reached-cached-attention-read-fits-the-source-port
  (b* ((rom (s260-trained-tensors))
       (p (list 1 finish-rx))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal bank '(:kc :vc)) rd)
             (signed-byte-p 16 (acl2::tp-read rd (acl2::tp-get :ram s) nil nil))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-the-live-cached-coordinate-identifies-the-exact-trained-transaction
                 (:instance s260-all-model-attention-cache-arguments-are-signed16-on-the-legal-source-coordinates
                   (q (s260-saved-cursor
                         (s260-state-after-pins segment launched (s260-source-configuration))
                         (s260-source-configuration)))
                   (tape (acl2::tp-get :tape
                           (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                 (:instance s260-an-aligned-bank-fetch-is-the-reference-cache-operand
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
           :in-theory (union-theories '(member-equal (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-reference-cache-operand-has-the-correct-stored-bit
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal bank '(:kc :vc)) rd
                  (natp plane) (< plane 16))
             (s260-cache-key-bit-agrees rd plane before s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-an-aligned-bank-fetch-is-the-reference-cache-operand
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-reached-cache-read-address-is-an-in-range-model-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-matched-cached-plan-has-the-correct-bit-for-every-attention-cache-fetch
                   (pins segment) (initial launched) (edge origin) (rom (s260-trained-tensors)) (s running)
                   (count (- (len (acl2::tp-get :tape running)) (nfix (acl2::tp-get :cached running)))))
                 (:instance s260-a-valid-bit-of-an-agreeing-cache-matches
                   (prior launched) (model running)
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses
                             (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running)))))))
           :in-theory (union-theories '(s260-cached-step-origin-p posp natp)
                                      (theory 'minimal-theory)))))

; Combine the observed ports, the matched word, and the reference transaction.

(defthmd s260-the-reference-cache-read-sets-the-physical-fetch-contacts
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
    (implies (and (bitp rx) (member-eq bank '(:kc :vc))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (equal (acl2::tp-get :age s) 0) rd)
             (and (s260-cache-address-p rd)
                  (equal (car rd) bank)
                  (s260-plane-bank-controls-in-range (s260-cache-key-plane rd plane) pre)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) pre) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) pre) (s14-flat-address rd)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-reached-cache-read-address-is-an-in-range-model-key
                 s260-sampled-cache-read-enable-and-address-follow-the-transaction
                 (:instance stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
                   (half (4vec-part-select 14 1
                           (s14-flat-address (s260-first-ordinary-read bank
                                               (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))))
                 (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
                   (a (s14-flat-address (s260-first-ordinary-read bank
                                         (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
                   (b (s14-flat-address (s260-first-ordinary-read bank
                                         (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))))
           :in-theory (union-theories '(s260-cache-key-plane s14-b (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-observed-cached-fetch-word-is-the-reference-word
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (post (mv-nth 2 (s260-instrumented-rise before p fixed)))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
       (half (4vec-part-select 14 1 (s14-flat-address rd))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal bank '(:kc :vc)) (equal (acl2::tp-get :age s) 0) rd)
             (equal (s260-bit-plane-word (s260-port-values
                       (s260-bank-plane-ports 16 (s260-kv-memory-unit bank) half '("DO")) post))
                    (s260-cache-model-word rd s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance s260-the-cache-observer-read-planes-assemble-the-addressed-reference-word
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (model (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (fetch-rx finish-rx)
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance s260-cache-observer-read-witness-is-a-plane-index
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (model (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (fetch-rx finish-rx)
                   (addr (s260-first-ordinary-read bank
                           (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                             (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                 (:instance s260-the-reference-cache-read-sets-the-physical-fetch-contacts
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (plane (s260-cache-observer-read-witness
                            (s260-first-ordinary-read bank
                              (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                            (s260-state-after-pins segment launched (s260-source-configuration))
                            (s260-reference-after-pins segment origin (s260-trained-tensors) running)
                            finish-rx)))
                 (:instance s260-a-cached-reference-cache-operand-has-the-correct-stored-bit
                   (plane (s260-cache-observer-read-witness
                            (s260-first-ordinary-read bank
                              (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                                (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                            (s260-state-after-pins segment launched (s260-source-configuration))
                            (s260-reference-after-pins segment origin (s260-trained-tensors) running)
                            finish-rx))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-rtl-every-cached-cache-read-row-matches-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal bank '(:kc :vc)) (bitp half))
             (equal (s260-kv-half-row bank (s260-kv-memory-unit bank) half nil pre post)
                    (and (equal (acl2::tp-get :age s) 0) rd
                         (equal half (4vec-part-select 14 1 (s14-flat-address rd)))
                         (list (list bank rd (acl2::tp-read rd (acl2::tp-get :ram s) nil nil)))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 s260-reached-cached-attention-read-fits-the-source-port
                 s260-the-observed-cached-fetch-word-is-the-reference-word
                 (:instance s260-running-cache-read-half-row-has-the-exact-reference-gate-and-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-cache-low-sixteen-bits-are-a-natural
                   (word (acl2::tp-read
                           (s260-first-ordinary-read bank
                             (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                               (s260-reference-after-pins segment origin (s260-trained-tensors) running))))
                           (acl2::tp-get :ram (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                           nil nil))))
           :in-theory (union-theories '(s260-cache-model-word bitops::cancel-loghead-under-logext
                                        acl2::logext-identity (:e posp) (:e nfix) (:e <))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defund s260-reference-cache-bank-read-rows (bank age tx)
  (b* ((addr (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
    (and (equal age 0) addr
         (list (list bank addr (cadr (nth 2 (cadr tx))))))))

(defthm stories260k-rtl-all-cached-cache-bank-reads-match-the-reference
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       ((mv & pre post) (s260-instrumented-rise before p fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (tx (acl2::m5d-inflight rom s))
       (unit (s260-kv-memory-unit bank)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (member-equal bank '(:kc :vc)))
             (equal (append (s260-kv-half-row bank unit 0 nil pre post)
                            (s260-kv-half-row bank unit 1 nil pre post))
                    (s260-reference-cache-bank-read-rows bank (acl2::tp-get :age s) tx))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-finishing-edge-and-its-prefix-are-matched
                 (:instance stories260k-rtl-every-cached-cache-read-row-matches-the-reference (half 0))
                 (:instance stories260k-rtl-every-cached-cache-read-row-matches-the-reference (half 1))
                 (:instance s260-an-aligned-bank-fetch-is-the-reference-cache-operand
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-the-reached-cache-read-address-is-an-in-range-model-key
                   (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rx finish-rx) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running)))
                 (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
                   (a (s14-flat-address (s260-first-ordinary-read bank
                         (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                           (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))
                   (b (s14-flat-address (s260-first-ordinary-read bank
                         (s260-direct-read-addresses (acl2::m5d-inflight (s260-trained-tensors)
                           (s260-reference-after-pins segment origin (s260-trained-tensors) running))))))))
           :in-theory (union-theories '(s260-reference-cache-bank-read-rows
                                        binary-append bitp (:e bitp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
