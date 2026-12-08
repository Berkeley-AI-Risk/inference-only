(in-package "SV")

(include-book "source-running-cache-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The qualified fetch returns the old cache word. A clock without a fetch
; preserves the selected half and its registered word up to operand issue.

(defund s260-cache-read-port-bit (prefix sample)
  (4vec-part-select 0 1 (s260-pin (append prefix "DO") sample)))

(defthmd s260-cache-output-and-registered-read-bit-agree-on-a-low-sample
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (member-equal prefix (s260-cache-planes))
             (equal (s260-cache-read-port-bit prefix pre)
                    (4vec-part-select 0 1 (s260-pin (append prefix "bp_reg_sync") pre)))))
  :hints (("Goal" :use
             (:instance s260-primitive-cache-write-and-read-addresses-denote-from-source-pins (postp nil))
           :in-theory (union-theories
             '(s260-cache-read-port-bit s260-plane-wiring-inputs s260-plane-wiring-outputs
               s260-child-paths s260-port-values s260-pin binary-append endp atom
               s260-cropping-the-primitive-output-keeps-its-lowest-bit car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-a-qualified-cache-fetch-returns-the-selected-stored-bit-on-the-next-clock
  (b* ((fixed (s260-source-configuration))
       ((mv next before &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 sample-rx) fixed)))
       (bank (car addr)) (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr)))
    (implies (and (bitp fetch-rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-plane-bank-controls-in-range prefix before)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) before) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) before) (s14-flat-address addr)))
             (equal (s260-cache-read-port-bit prefix after)
                    (s260-saved-cache-bit prefix idx prior))))
  :hints (("Goal" :cases ((equal (car addr) :kc)) :use
           (s260-cache-key-plane-and-offset-are-implemented
            s260-in-range-cache-address-fits-the-physical-address-pins
            (:instance s260-any-known-physical-cache-address-has-a-binary-local-address (a (s14-flat-address addr)))
            (:instance s260-saved-cache-bit-denotes-at-any-released-low-sample
             (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr)) (rx fetch-rx))
            (:instance stories260k-rtl-configured-cache-plane-state-advances-to-the-next-released-sample
             (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr))
             (pins (list 1 fetch-rx)) (rx sample-rx)))
           :in-theory (union-theories
             '(s260-bit-pins-are-four-state s260-cache-memory-bit s260-cache-read-port-bit
               s260-expected-cache-plane-inputs s260-half-qualified-cache-enable s260-cache-plane-gate-inputs
               s260-cache-address-p s260-cache-key-plane s260-cache-key-offset s260-kv-memory-unit
               s260-cache-read-enable-pin s260-cache-write-enable-pin s260-cache-read-address-pin s260-kv-field
               s260-plane-path s260-child-paths s260-port-values s260-core-pin s260-pin
               unsigned-byte-p integer-range-p natp s260-any-known-physical-cache-address-has-a-binary-local-address
               member-equal eq atom endp (:e atom) (:e consp) (:e append) (:e binary-+) (:e zp)
               (:e equal) (:e 4vec-p) (:e bitp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-cache-read-output-holds-through-an-edge-without-a-fetch
  (b* ((fixed (s260-source-configuration))
       ((mv next before &) (s260-instrumented-rise prior (list 1 wait-rx) fixed))
       (after (mv-nth 1 (s260-instrumented-rise next (list 1 sample-rx) fixed)))
       (bank (car addr)) (prefix (s260-cache-key-plane addr plane)))
    (implies (and (bitp wait-rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-plane-bank-controls-in-range prefix before)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) before) 0))
             (equal (s260-cache-read-port-bit prefix after) (s260-cache-read-port-bit prefix before))))
  :hints (("Goal" :cases ((equal (car addr) :kc)) :use
           (s260-cache-key-plane-and-offset-are-implemented
            (:instance s260-cache-output-and-registered-read-bit-agree-on-a-low-sample
             (prefix (s260-cache-key-plane addr plane)) (fixed (s260-source-configuration))
             (pins (list 1 wait-rx)))
            (:instance stories260k-rtl-configured-cache-plane-state-advances-to-the-next-released-sample
             (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr))
             (pins (list 1 wait-rx)) (rx sample-rx)))
           :in-theory (union-theories
             '(s260-bit-pins-are-four-state s260-cache-read-port-bit s260-expected-cache-plane-inputs
               s260-half-qualified-cache-enable s260-cache-plane-gate-inputs s260-cache-address-p
               s260-cache-key-plane s260-kv-memory-unit s260-cache-read-enable-pin
               s260-cache-write-enable-pin s260-kv-field s260-plane-path s260-child-paths
               s260-port-values s260-core-pin s260-pin member-equal eq atom endp (:e atom)
               (:e consp) (:e equal) (:e append) (:e 4vec-p) (:e bitp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-reached-cache-bit-survives-the-idle-clock-after-fetch
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-instrumented-rise s2 (list 1 issue-rx) fixed)))
       (bank (car addr)) (prefix (s260-cache-key-plane addr plane)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-plane-bank-controls-in-range prefix fetch) (s260-plane-bank-controls-in-range prefix wait)
                  (s260-cache-key-bit-agrees addr plane prior model)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) fetch) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) fetch) (s14-flat-address addr))
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) wait) 0))
             (equal (s260-cache-read-port-bit prefix issue) (s260-reference-cache-bit addr plane model))))
  :hints (("Goal" :use
             ((:instance stories260k-rtl-a-qualified-cache-fetch-returns-the-selected-stored-bit-on-the-next-clock
               (sample-rx wait-rx))
              (:instance stories260k-rtl-the-cache-read-output-holds-through-an-edge-without-a-fetch
               (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))
               (sample-rx issue-rx)))
           :in-theory (union-theories '(s260-cache-key-bit-agrees) (theory 'minimal-theory)))))

(defthmd stories260k-rtl-the-cache-fetch-half-survives-the-idle-clock
  (b* ((fixed (s260-source-configuration))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       (issue (mv-nth 1 (s260-instrumented-rise s2 (list 1 issue-rx) fixed)))
       (bank (car addr)))
    (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-cache-address-p addr)
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) fetch) 1)
                  (equal (s260-core-pin (s260-cache-read-address-pin bank) fetch) (s14-flat-address addr))
                  (equal (s260-core-pin (s260-cache-read-enable-pin bank) wait) 0))
             (equal (s260-core-pin (s260-kv-half-select bank) issue)
                    (4vec-part-select 14 1 (s14-flat-address addr)))))
  :hints (("Goal" :use
             ((:instance stories260k-rtl-the-cache-half-selector-advances-to-the-next-released-sample
               (bank (car addr)) (pins (list 1 fetch-rx)) (rx wait-rx) (fixed (s260-source-configuration)))
              (:instance stories260k-rtl-the-cache-half-selector-advances-to-the-next-released-sample
               (bank (car addr)) (pins (list 1 wait-rx)) (rx issue-rx) (fixed (s260-source-configuration))
               (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))))))
           :in-theory (union-theories
             '(s260-cache-address-p s260-bit-pins-are-four-state (:e bitp) (:e 4vec-p) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defun s260-sequential-cache-plane-output-paths (n start unit half)
  (declare (xargs :measure (nfix n)))
  (if (zp n) nil
    (cons (append (s260-plane-path unit half (nfix start)) "DO")
          (s260-sequential-cache-plane-output-paths (1- n) (1+ (nfix start)) unit half))))

(defthmd s260-sequential-cache-plane-paths-are-in-observer-order
  (implies (and (member-equal bank '(:kc :vc)) (bitp half))
           (equal (s260-sequential-cache-plane-output-paths 16 0 (s260-kv-memory-unit bank) half)
                  (s260-bank-plane-ports 16 (s260-kv-memory-unit bank) half '("DO"))))
  :hints (("Goal" :cases ((eq bank :kc) (equal half 0))
           :in-theory (union-theories
             '(member-equal bitp s260-kv-memory-unit (:e s260-sequential-cache-plane-output-paths)
               (:e s260-bank-plane-ports) (:e equal))
             (theory 'minimal-theory)))))

(defun s260-word-bits-in-cache-plane-order (n start word)
  (declare (xargs :measure (nfix n)))
  (if (zp n) nil
    (cons (loghead 1 (logtail (nfix start) word))
          (s260-word-bits-in-cache-plane-order (1- n) (1+ (nfix start)) word))))

(defthmd s260-binary-bit-is-unchanged-by-observer-reading
  (implies (bitp b) (equal (s260-pin-word b 1 nil) b))
  :hints (("Goal" :cases ((equal b 0)) :in-theory (enable bitp s260-pin-word))))

(defthmd s260-cache-word-splits-at-the-lowest-bit
  (implies (posp n)
           (equal (loghead n (logtail (nfix start) word))
                  (+ (loghead 1 (logtail (nfix start) word))
                     (* 2 (loghead (1- n) (logtail (1+ (nfix start)) word))))))
  :hints (("Goal" :use (:instance bitops::loghead** (size n) (i (logtail (nfix start) word)))
           :in-theory (e/d (logcons bitops::logcdr-of-logtail)
                           (loghead logtail bitops::loghead**)))))

(defthmd s260-binary-plane-bits-reconstruct-the-observed-word
  (equal (s260-bit-plane-word (s260-word-bits-in-cache-plane-order n start word))
         (loghead (nfix n) (logtail (nfix start) word)))
  :hints (("Goal" :induct (s260-word-bits-in-cache-plane-order n start word)
           :in-theory (e/d (s260-word-bits-in-cache-plane-order s260-bit-plane-word
                            s260-binary-bit-is-unchanged-by-observer-reading
                            s260-cache-word-splits-at-the-lowest-bit)
                           (loghead logtail s260-pin-word)))
          ("Subgoal *1/2" :use s260-cache-word-splits-at-the-lowest-bit)))

(defun s260-cache-plane-low-bits (n start unit half pre)
  (declare (xargs :measure (nfix n)))
  (if (zp n) nil
    (cons (s260-cache-read-port-bit (s260-plane-path unit half (nfix start)) pre)
          (s260-cache-plane-low-bits (1- n) (1+ (nfix start)) unit half pre))))

(defthmd s260-reading-the-cache-plane-low-bits-does-not-change-the-observed-word
  (equal (s260-bit-plane-word (s260-port-values (s260-sequential-cache-plane-output-paths n start unit half) pre))
         (s260-bit-plane-word (s260-cache-plane-low-bits n start unit half pre)))
  :hints (("Goal" :induct (s260-cache-plane-low-bits n start unit half pre)
           :in-theory (e/d (s260-sequential-cache-plane-output-paths s260-cache-plane-low-bits
                            s260-cache-read-port-bit s260-bit-plane-word s260-port-values
                            s260-pin s260-pin-word s260-select-bit-twice)
                           (4vec-part-select s260-plane-path)))))

(defun s260-first-cache-plane-with-different-bit (n start unit half pre word)
  (declare (xargs :measure (nfix n)))
  (cond ((zp n) nil)
        ((equal (s260-cache-read-port-bit (s260-plane-path unit half (nfix start)) pre)
                (loghead 1 (logtail (nfix start) word)))
         (s260-first-cache-plane-with-different-bit (1- n) (1+ (nfix start)) unit half pre word))
        (t (nfix start))))

(defthmd s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
  (b* ((plane (s260-first-cache-plane-with-different-bit n start unit half pre word)))
    (implies (natp start)
             (and (iff plane
                   (not (equal (s260-cache-plane-low-bits n start unit half pre)
                               (s260-word-bits-in-cache-plane-order n start word))))
                  (implies plane
                    (and (natp plane) (<= start plane) (< plane (+ start (nfix n)))
                         (not (equal (s260-cache-read-port-bit (s260-plane-path unit half plane) pre)
                                     (loghead 1 (logtail plane word)))))))))
  :hints (("Goal" :induct (s260-first-cache-plane-with-different-bit n start unit half pre word)
           :in-theory (e/d (s260-first-cache-plane-with-different-bit s260-cache-plane-low-bits
                            s260-word-bits-in-cache-plane-order)
                           (s260-cache-read-port-bit s260-plane-path loghead logtail)))))

(defthmd s260-reference-cache-bit-uses-the-low-sixteen-bits-of-the-model-word
  (implies (and (natp plane) (< plane 16))
           (equal (s260-reference-cache-bit addr plane s)
                  (loghead 1 (logtail plane (loghead 16 (acl2::tp-read addr (acl2::tp-get :ram s) nil nil))))))
  :hints (("Goal" :in-theory (e/d (s260-reference-cache-bit 4vec-part-select 4vec-rsh
                            4vec-shift-core 4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower)
                           (loghead logtail acl2::tp-read)))))

(defthmd s260-binary-cache-plane-vector-determines-the-measured-operand
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (unit (s260-kv-memory-unit bank)))
    (implies (and (member-equal bank '(:kc :vc)) (bitp half) (unsigned-byte-p 16 word)
                  (equal (s260-core-pin (s260-kv-half-select bank) pre) half)
                  (equal (s260-cache-plane-low-bits 16 0 unit half pre)
                         (s260-word-bits-in-cache-plane-order 16 0 word)))
             (equal (s260-core-pin (s260-kv-word-output bank) pre) word)))
  :hints (("Goal" :do-not '(preprocess) :use
            (stories260k-rtl-the-selected-cache-operand-equals-the-observed-plane-word
             s260-sequential-cache-plane-paths-are-in-observer-order
             (:instance s260-reading-the-cache-plane-low-bits-does-not-change-the-observed-word
              (n 16) (start 0) (unit (s260-kv-memory-unit bank))
              (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
             (:instance s260-binary-plane-bits-reconstruct-the-observed-word (n 16) (start 0)))
           :in-theory (union-theories
             '(s260-cache-half-samples bitops::logtail-of-0-i acl2::loghead-identity
               acl2::unsigned-byte-p-forward acl2::loghead-type acl2::ifix-when-integerp
               unsigned-byte-p integer-range-p natp
               (:e nfix) (:e natp) (:e bitp) (:e equal))
             (theory 'minimal-theory)))))

(defthmd s260-use-plane-zero-for-shared-cache-controls
  (implies (syntaxp (not (equal i ''0)))
           (equal (s260-plane-bank-controls-in-range (s260-cache-key-plane addr i) pre)
                  (s260-plane-bank-controls-in-range (s260-cache-key-plane addr 0) pre)))
  :hints (("Goal" :in-theory (union-theories
             '(s260-plane-bank-controls-in-range s260-cache-key-plane s260-cache-plane-gate-inputs
               s260-plane-path car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defund s260-cache-fetch-and-wait-p (addr pre wait)
  (b* ((bank (car addr)) (en (s260-cache-read-enable-pin bank))
       (prefix (s260-cache-key-plane addr 0)))
    (and (s260-plane-bank-controls-in-range prefix pre)
         (s260-plane-bank-controls-in-range prefix wait)
         (equal (s260-core-pin en pre) 1)
         (equal (s260-core-pin (s260-cache-read-address-pin bank) pre) (s14-flat-address addr))
         (equal (s260-core-pin en wait) 0))))

(defund s260-cache-issue-sample (prior fetch-rx wait-rx issue-rx)
  (b* ((fixed (s260-source-configuration))
       ((mv s1 & &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv s2 & &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed))
       ((mv & issue &) (s260-instrumented-rise s2 (list 1 issue-rx) fixed)))
    issue))

(defund s260-cache-model-word (addr model)
  (loghead 16 (acl2::tp-read addr (acl2::tp-get :ram model) nil nil)))

(defund s260-cache-issue-plane-witness (addr prior model fetch-rx wait-rx issue-rx)
  (s260-first-cache-plane-with-different-bit 16 0 (s260-kv-memory-unit (car addr))
     (4vec-part-select 14 1 (s14-flat-address addr))
     (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx) (s260-cache-model-word addr model)))

(defthmd s260-cache-issue-witness-is-an-index-with-a-reference-bit-mismatch
  (b* ((sample (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx))
       (plane (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx)))
    (implies plane
             (and (natp plane) (< plane 16)
                  (not (equal (s260-cache-read-port-bit (s260-cache-key-plane addr plane) sample)
                              (s260-reference-cache-bit addr plane model))))))
  :hints (("Goal" :use
             ((:instance s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
               (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
               (half (4vec-part-select 14 1 (s14-flat-address addr)))
               (pre (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx))
               (word (s260-cache-model-word addr model)))
              (:instance s260-reference-cache-bit-uses-the-low-sixteen-bits-of-the-model-word
               (s model) (plane (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx))))
           :in-theory (union-theories
             '(s260-cache-issue-plane-witness s260-cache-key-plane s260-cache-model-word
               (:e nfix) (:e natp) (:e binary-+) iff)
             (theory 'minimal-theory)))))

(defthmd s260-a-correctly-retired-cache-word-has-every-correct-bit-at-issue
  (b* ((fixed (s260-source-configuration))
       (prior (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom initial-model))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
    (implies (and (acl2::tp-pins-p pins) (s260-cache-address-p addr)
                  (s260-core-matches-running-model initial fixed initial-model rom)
                  (s260-compute-segment-p pins initial fixed) (s260-model-without-cancel pins edge rom initial-model)
                  (s260-retired-results-agree pins initial fixed edge rom initial-model)
                  (s260-reference-cache-key-written-p addr pins edge rom initial-model)
                  (bitp fetch-rx) (bitp wait-rx) (s260-cache-fetch-and-wait-p addr fetch wait))
             (not (s260-cache-issue-plane-witness addr prior model fetch-rx wait-rx issue-rx))))
  :hints (("Goal"
           :use
           ((:instance s260-cache-issue-witness-is-an-index-with-a-reference-bit-mismatch
             (prior (s260-state-after-pins pins initial (s260-source-configuration)))
             (model (s260-reference-after-pins pins edge rom initial-model)))
            (:instance stories260k-rtl-correct-retirements-preserve-cache-bits-and-establish-agreement-at-every-written-key
             (prior initial) (s initial-model)
             (plane (s260-cache-issue-plane-witness addr
                     (s260-state-after-pins pins initial (s260-source-configuration))
                     (s260-reference-after-pins pins edge rom initial-model) fetch-rx wait-rx issue-rx)))
            (:instance stories260k-rtl-the-reached-cache-bit-survives-the-idle-clock-after-fetch
             (prior (s260-state-after-pins pins initial (s260-source-configuration)))
             (model (s260-reference-after-pins pins edge rom initial-model))
             (plane (s260-cache-issue-plane-witness addr
                     (s260-state-after-pins pins initial (s260-source-configuration))
                     (s260-reference-after-pins pins edge rom initial-model) fetch-rx wait-rx issue-rx))))
           :in-theory (union-theories
             '(s260-cache-issue-sample s260-cache-fetch-and-wait-p
               s260-use-plane-zero-for-shared-cache-controls iff car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-fetching-a-correctly-retired-cache-key-supplies-the-reference-operand-word
  (b* ((fixed (s260-source-configuration))
       (prior (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom initial-model))
       ((mv s1 fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
       ((mv & wait &) (s260-instrumented-rise s1 (list 1 wait-rx) fixed)))
    (implies (and (acl2::tp-pins-p pins) (s260-cache-address-p addr)
                  (s260-core-matches-running-model initial fixed initial-model rom)
                  (s260-compute-segment-p pins initial fixed) (s260-model-without-cancel pins edge rom initial-model)
                  (s260-retired-results-agree pins initial fixed edge rom initial-model)
                  (s260-reference-cache-key-written-p addr pins edge rom initial-model)
                  (bitp fetch-rx) (bitp wait-rx) (s260-cache-fetch-and-wait-p addr fetch wait))
             (equal (s260-core-pin (s260-kv-word-output (car addr))
                      (s260-cache-issue-sample prior fetch-rx wait-rx issue-rx))
                    (s260-cache-model-word addr model))))
  :hints (("Goal" :use
            (s260-a-correctly-retired-cache-word-has-every-correct-bit-at-issue
             s260-in-range-cache-address-fits-the-physical-address-pins
             (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
              (a (s14-flat-address addr)) (b (s14-flat-address addr)))
             (:instance s260-cache-plane-witness-finds-a-bit-when-the-word-bits-differ
              (n 16) (start 0) (unit (s260-kv-memory-unit (car addr)))
              (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (pre (s260-cache-issue-sample (s260-state-after-pins pins initial (s260-source-configuration))
                                           fetch-rx wait-rx issue-rx))
              (word (s260-cache-model-word addr (s260-reference-after-pins pins edge rom initial-model))))
             (:instance stories260k-rtl-the-cache-fetch-half-survives-the-idle-clock
              (prior (s260-state-after-pins pins initial (s260-source-configuration))))
             (:instance s260-binary-cache-plane-vector-determines-the-measured-operand
              (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr)))
              (word (s260-cache-model-word addr (s260-reference-after-pins pins edge rom initial-model)))
              (fixed (s260-source-configuration)) (pins (list 1 issue-rx))
              (prior (mv-nth 0 (s260-instrumented-rise
                               (mv-nth 0 (s260-instrumented-rise
                                          (s260-state-after-pins pins initial (s260-source-configuration))
                                          (list 1 fetch-rx) (s260-source-configuration)))
                               (list 1 wait-rx) (s260-source-configuration))))))
           :in-theory (union-theories
             '(s260-cache-address-p s260-cache-issue-plane-witness s260-cache-issue-sample
               s260-cache-fetch-and-wait-p s260-cache-model-word acl2::unsigned-byte-p-loghead
               iff (:e natp) (:e nfix) (:e binary-+) car-cons cdr-cons)
             (theory 'minimal-theory)))))
