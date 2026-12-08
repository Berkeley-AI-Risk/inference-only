(in-package "SV")

(include-book "source-running-cache-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-cache-store-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-retired-slow-requests" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; A correct retirement at a cache key establishes agreement at that key.
; The two storage equations preserve agreement across unrelated stores.

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local
 (fgl::def-fgl-thm s260-cache-geometry-uniquely-encodes-all-three-fields
  (implies (and (unsigned-byte-p 3 a-layer) (< a-layer 5)
                (unsigned-byte-p 7 a-time) (unsigned-byte-p 5 a-coordinate)
                (unsigned-byte-p 3 b-layer) (< b-layer 5)
                (unsigned-byte-p 7 b-time) (unsigned-byte-p 5 b-coordinate))
           (equal (equal (+ (* 4096 a-layer) (* 32 a-time) a-coordinate)
                         (+ (* 4096 b-layer) (* 32 b-time) b-coordinate))
                  (and (equal a-layer b-layer) (equal a-time b-time)
                       (equal a-coordinate b-coordinate))))
  :rule-classes nil))

(defthmd s260-cache-logical-key-is-a-four-tuple
  (implies (s260-cache-address-p addr)
           (equal (list (car addr) (nth 1 addr) (nth 2 addr) (nth 3 addr)) addr))
  :hints (("Goal" :do-not '(eliminate-destructors generalize)
           :use ((:instance acl2::car-cdr-elim (x addr))
                 (:instance acl2::car-cdr-elim (x (cdr addr)))
                 (:instance acl2::car-cdr-elim (x (cddr addr)))
                 (:instance acl2::car-cdr-elim (x (cdddr addr))))
           :expand ((len addr) (len (cdr addr)) (len (cddr addr)) (len (cdddr addr))
                    (true-listp addr) (true-listp (cdr addr)) (true-listp (cddr addr))
                    (true-listp (cdddr addr)) (true-listp (cddddr addr))
                    (nth 1 addr) (nth 2 addr) (nth 2 (cdr addr))
                    (nth 1 (cdr addr)) (nth 1 (cddr addr)))
           :in-theory (enable s260-cache-address-p nth))))

(defthmd s260-same-cache-bank-and-flat-address-identifies-the-same-logical-key
  (implies (and (s260-cache-address-p a) (s260-cache-address-p b) (equal (car a) (car b)))
           (equal (equal (s14-flat-address a) (s14-flat-address b)) (equal a b)))
  :hints (("Goal" :do-not '(preprocess) :use
             ((:instance s260-cache-logical-key-is-a-four-tuple (addr a))
              (:instance s260-cache-logical-key-is-a-four-tuple (addr b))
              (:instance s260-cache-geometry-uniquely-encodes-all-three-fields
               (a-layer (nth 1 a)) (a-time (nth 2 a)) (a-coordinate (nth 3 a))
               (b-layer (nth 1 b)) (b-time (nth 2 b)) (b-coordinate (nth 3 b))))
           :in-theory (union-theories '(s260-cache-address-p s14-flat-address member-equal
                eq (:e car) (:e cdr) (:e equal) (:e consp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd s260-cache-upper-address-bit-denotes-for-binary-addresses
  (implies (integerp addr)
           (equal (4vec-part-select 14 1 addr) (loghead 1 (logtail 14 addr))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                                 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-p-when-integerp)
                                (loghead logtail)))))

(local
 (fgl::def-fgl-thm s260-fitting-cache-address-is-the-half-and-local-offset
  (implies (and (unsigned-byte-p 15 a) (unsigned-byte-p 15 b))
           (equal (and (equal (loghead 14 a) (loghead 14 b))
                       (equal (loghead 1 (logtail 14 a)) (loghead 1 (logtail 14 b))))
                  (equal a b)))
  :rule-classes nil))

(defthmd s260-cache-physical-address-is-the-half-and-its-local-offset
  (implies (and (unsigned-byte-p 15 a) (unsigned-byte-p 15 b))
           (and (bitp (4vec-part-select 14 1 a))
                (unsigned-byte-p 14 (loghead 14 a))
                (equal (and (equal (loghead 14 a) (loghead 14 b))
                            (equal (4vec-part-select 14 1 a) (4vec-part-select 14 1 b)))
                       (equal a b))))
  :hints (("Goal" :use s260-fitting-cache-address-is-the-half-and-local-offset
           :in-theory (e/d (s260-cache-upper-address-bit-denotes-for-binary-addresses)
                           (unsigned-byte-p loghead logtail)))))

(defund s260-cache-key-plane (addr plane)
  (s260-plane-path (s260-kv-memory-unit (car addr)) (4vec-part-select 14 1 (s14-flat-address addr)) plane))

(defund s260-cache-key-offset (addr)
  (loghead 14 (s14-flat-address addr)))

(defthmd s260-cache-key-plane-and-offset-are-implemented
  (implies (and (s260-cache-address-p addr) (natp plane) (< plane 16))
           (and (member-equal (car addr) '(:kc :vc))
                (bitp (4vec-part-select 14 1 (s14-flat-address addr)))
                (member-equal (s260-cache-key-plane addr plane) (s260-cache-planes))
                (unsigned-byte-p 14 (s260-cache-key-offset addr))))
  :hints (("Goal" :use
             (s260-in-range-cache-address-fits-the-physical-address-pins
              (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
               (a (s14-flat-address addr)) (b (s14-flat-address addr)))
              (:instance s260-named-plane-of-either-cache-half-is-checked
               (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr))) (i plane)))
           :in-theory (union-theories
              '(s260-cache-key-plane s260-cache-key-offset s260-cache-address-p (:e equal))
              (theory 'minimal-theory)))))

(defthmd s260-observed-cache-plane-write-is-addressed-by-the-full-bank-address
  (b* ((prefix (s260-cache-key-plane addr plane))
       (idx (s260-cache-key-offset addr))
       ((list & we) (s260-port-values (s260-cache-bank-enable-paths (car addr)) pre))
       ((list & wa) (s260-port-values (s260-cache-bank-address-paths (car addr)) pre)))
    (implies (and (s260-cache-address-p addr) (natp plane)
                  (implies (equal we 1) (unsigned-byte-p 15 wa)))
             (equal (s260-physical-plane-store-at-address prefix idx pre)
                    (if (and (equal we 1) (equal wa (s14-flat-address addr)))
                        (list (4vec-part-select plane 1 (s260-core-pin "result" pre)))
                      nil))))
  :hints (("Goal" :cases ((equal (car addr) :kc)) :use
            (s260-in-range-cache-address-fits-the-physical-address-pins
             (:instance s260-cache-physical-address-is-the-half-and-its-local-offset
              (a (s14-flat-address addr))
              (b (cadr (s260-port-values (s260-cache-bank-address-paths (car addr)) pre))))
             (:instance s260-any-known-physical-cache-address-has-a-binary-local-address
              (a (cadr (s260-port-values (s260-cache-bank-address-paths (car addr)) pre)))))
           :in-theory (union-theories
             '(s260-cache-address-p s260-cache-key-plane s260-cache-key-offset
               s260-physical-plane-store-at-address s260-expected-cache-plane-inputs
               s260-half-qualified-cache-enable s260-cache-plane-gate-inputs
               s260-kv-memory-unit s260-cache-bank-enable-paths s260-cache-bank-address-paths
               s260-cache-read-enable-pin s260-cache-write-enable-pin s260-cache-read-address-pin
               s260-kv-field s260-plane-path s260-child-paths s260-port-values
               s260-select-bit-twice unsigned-byte-p integer-range-p natp nfix nth member-equal
               eq atom endp (:e atom) (:e bitp) (:e consp) (:e equal) (:e append) (:e cons)
               (:e binary-+) (:e zp) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd s260-reference-directed-cache-store-targets-the-full-logical-key
  (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       (measured (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane)
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (equal (s260-physical-plane-store-at-address
                      (s260-cache-key-plane addr plane) (s260-cache-key-offset addr) measured)
                    (if (s260-writes-this-scratch-key addr tx age)
                        (list (4vec-part-select plane 1 (s260-core-pin "result" measured)))
                      nil))))
  :hints (("Goal" :do-not '(preprocess) :use
            ((:instance stories260k-rtl-cache-requests-and-addresses-follow-the-running-reference-transaction
              (bank (car addr)))
             s260-live-reference-cache-keys-are-in-range s260-in-range-cache-address-fits-the-physical-address-pins
             (:instance s260-in-range-cache-address-fits-the-physical-address-pins (addr (nth 2 (acl2::m5d-inflight rom s))))
             (:instance s260-same-cache-bank-and-flat-address-identifies-the-same-logical-key
              (a addr) (b (nth 2 (acl2::m5d-inflight rom s))))
             (:instance s260-observed-cache-plane-write-is-addressed-by-the-full-bank-address
              (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories
             '(s260-writes-this-scratch-key s260-cache-address-p s14-b eq
               (:e equal) car-cons cdr-cons cons-equal)
             (theory 'minimal-theory)))))

(defthmd stories260k-rtl-only-the-reached-reference-store-can-change-the-addressed-cache-bit
  (b* ((fixed (s260-source-configuration))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))
       ((mv next measured &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))
       (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
             (equal (s260-saved-cache-bit prefix idx next)
                    (if (s260-writes-this-scratch-key addr tx age)
                        (4vec-part-select plane 1 (s260-core-pin "result" measured))
                      (s260-saved-cache-bit prefix idx prior)))))
  :hints (("Goal" :use
             (s260-cache-key-plane-and-offset-are-implemented
              (:instance s260-reference-directed-cache-store-targets-the-full-logical-key
               (fixed (s260-source-configuration)))
              (:instance stories260k-rtl-running-reference-keeps-the-cache-plane-controls-in-range
               (bank (car addr)) (half (4vec-part-select 14 1 (s14-flat-address addr)))
               (fixed (s260-source-configuration)))
              (:instance s260-saved-cache-bit-advances-by-the-physical-write
               (prefix (s260-cache-key-plane addr plane)) (idx (s260-cache-key-offset addr))))
           :in-theory (union-theories '(s260-cache-key-plane car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-reference-cache-bit (addr plane model)
  (4vec-part-select plane 1 (acl2::tp-read addr (acl2::tp-get :ram model) nil nil)))

(defthmd s260-reference-cache-bit-advances-with-the-logical-store
  (b* ((model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (s260-cache-address-p addr) (acl2::m5d-engine-valid rom s)
                  (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
             (equal (s260-reference-cache-bit addr plane model)
                    (if (s260-writes-this-scratch-key addr tx age)
                        (4vec-part-select plane 1 (ifix (nth 3 tx)))
                      (s260-reference-cache-bit addr plane s)))))
  :hints (("Goal" :use
            (s260-transaction-destination-is-a-list s260-running-reference-ram-on-every-store
             (:instance s260-ram-read-after-transaction-write
              (dst (nth 2 (acl2::m5d-inflight rom s))) (value (nth 3 (acl2::m5d-inflight rom s)))
              (ram (acl2::tp-get :ram s)) (rom nil) (tape nil)))
           :in-theory (union-theories
             '(s260-reference-cache-bit s260-writes-this-scratch-key s260-cache-address-p
               member-equal eq (:e consp) (:e equal))
             (theory 'minimal-theory)))))

(defthmd s260-the-retirement-word-preserves-each-of-the-sixteen-cache-bits
  (implies (and (natp plane) (< plane 16))
           (equal (4vec-part-select plane 1 (loghead 64 value))
                  (4vec-part-select plane 1 (ifix value))))
  :hints (("Goal" :in-theory
                  (e/d (4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                        4vec 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-p-when-integerp)
                       (loghead logtail)))))

(defund s260-cache-key-bit-agrees (addr plane prior model)
  (equal (s260-saved-cache-bit (s260-cache-key-plane addr plane) (s260-cache-key-offset addr) prior)
         (s260-reference-cache-bit addr plane model)))

(defthmd stories260k-rtl-a-correct-retirement-makes-the-written-cache-bit-match-the-reference
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
       (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (bitp rx) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-completed-result-agrees pre tx age))
             (equal (s260-cache-key-bit-agrees addr plane next model)
                    (or (s260-writes-this-scratch-key addr tx age)
                        (s260-cache-key-bit-agrees addr plane prior s)))))
  :hints (("Goal" :use
            (stories260k-rtl-only-the-reached-reference-store-can-change-the-addressed-cache-bit
             s260-reference-cache-bit-advances-with-the-logical-store
             (:instance s260-same-command-contact
              (path '("core" . "result")) (pins (list 1 rx)) (fixed (s260-source-configuration)))
             (:instance s260-same-service-state (pins (list 1 rx)) (fixed (s260-source-configuration)))
             (:instance s260-the-retirement-word-preserves-each-of-the-sixteen-cache-bits
              (value (nth 3 (acl2::m5d-inflight rom s)))))
           :in-theory (union-theories
             '(s260-cache-key-bit-agrees s260-core-matches-running-model s260-core-pin
               s260-completed-result-agrees s260-writes-this-scratch-key
               (:e s260-original-name-p) (:e equal) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-correct-retirement-preserves-the-cache-bit-for-a-released-pin-pair
  (b* ((fixed (s260-source-configuration))
       ((mv next pre &) (s260-service-rise prior p fixed))
       (model (mv-nth 0 (acl2::tp-cycle p edge rom s)))
       (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p s))
                  (s260-completed-result-agrees pre tx age))
             (equal (s260-cache-key-bit-agrees addr plane next model)
                    (or (s260-writes-this-scratch-key addr tx age)
                        (s260-cache-key-bit-agrees addr plane prior s)))))
  :hints (("Goal" :use
             ((:instance stories260k-rtl-a-correct-retirement-makes-the-written-cache-bit-match-the-reference
               (rx (cadr p))) s260-binary-pin-is-a-pair)
           :in-theory (union-theories '((:e bitp) eql) (theory 'minimal-theory)))))

(defun s260-reference-cache-key-written-p (addr pins edge rom s)
  (if (endp pins) nil
    (b* (((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
      (or (s260-writes-this-scratch-key addr (acl2::m5d-inflight rom s) (acl2::tp-get :age s))
          (s260-reference-cache-key-written-p addr (cdr pins) (1+ (nfix edge)) rom model)))))

(defthmd stories260k-rtl-correct-retirements-preserve-cache-bits-and-establish-agreement-at-every-written-key
  (b* ((fixed (s260-source-configuration)))
    (implies (and (acl2::tp-pins-p pins) (s260-cache-address-p addr) (natp plane) (< plane 16)
                  (s260-core-matches-running-model prior fixed s rom) (s260-compute-segment-p pins prior fixed)
                  (s260-model-without-cancel pins edge rom s) (s260-retired-results-agree pins prior fixed edge rom s))
             (iff (s260-cache-key-bit-agrees addr plane (s260-state-after-pins pins prior fixed)
                      (s260-reference-after-pins pins edge rom s))
                    (or (s260-reference-cache-key-written-p addr pins edge rom s)
                        (s260-cache-key-bit-agrees addr plane prior s)))))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior (s260-source-configuration) edge rom s)
           :in-theory (union-theories
             '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel
               s260-retired-results-agree s260-state-after-pins s260-reference-after-pins
               s260-reference-cache-key-written-p iff endp atom)
             (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use
             ((:instance s260-first-run-done-at-pair (p (car pins)) (fixed (s260-source-configuration)))
              (:instance s260-correct-retirement-preserves-the-cache-bit-for-a-released-pin-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior (s260-source-configuration))
                    (s260-model-without-cancel pins edge rom s) (s260-reference-cache-key-written-p addr pins edge rom s)
                    (s260-retired-results-agree pins prior (s260-source-configuration) edge rom s)
                    (s260-state-after-pins pins prior (s260-source-configuration))
                    (s260-reference-after-pins pins edge rom s)
                    (s260-state-after-pins (cdr pins)
                     (mv-nth 0 (s260-service-rise prior (car pins) (s260-source-configuration)))
                     (s260-source-configuration))
                    (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom
                     (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s)))
                    (s260-reference-cache-key-written-p addr (cdr pins) (1+ (nfix edge)) rom
                     (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-same-service-state iff endp atom car-cons cdr-cons cons-equal (:e equal))
                                     (theory 'minimal-theory)))))
