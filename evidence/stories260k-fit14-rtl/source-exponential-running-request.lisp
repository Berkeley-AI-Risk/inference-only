(in-package "SV")

(include-book "source-exponential-range-invariant" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; The running reference identifies exactly when the physical request is
; enabled. Only an enabled request needs a known input to the clamp.

(defthmd s260-only-the-exponential-operation-has-request-opcode
  (equal (equal (s14-op-code op *s14-operation-order*) 2) (equal op :lut))
  :hints (("Goal" :in-theory (enable s14-op-code))))

(defthmd s260-sampled-exponential-control-ports-are-the-three-pins
  (equal (s260-port-values (s260-exp-paths *s260-exp-request-port-signals*) pre)
         (list (s260-pin '("core" "exponential" . "request_valid_i") pre)
               (s260-pin '("core" "exponential" . "rst_n") pre)
               (s260-pin '("core" "exponential" . "clear_i") pre)))
  :hints (("Goal" :in-theory (enable s260-port-values s260-pin))))

(defthmd s260-running-exp-control-equivalence-by-contact
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (service (mv-nth 1 (s260-service-rise prior pins fixed))))
    (and (equal (s260-core-pin "live" pre) (s260-core-pin "live" service))
         (equal (s260-core-pin "age" pre) (s260-core-pin "age" service))
         (equal (s260-core-pin "op" pre) (s260-core-pin "op" service))
         (equal (s260-core-pin "rst_n" pre) (s260-core-pin "rst_n" service))
         (equal (s260-core-pin "cancel" pre) (s260-core-pin "cancel" service))))
  :hints (("Goal" :do-not '(preprocess)
           :use (
                 (:instance s260-same-command-contact (path '("core" . "live")))
                 (:instance s260-same-command-contact (path '("core" . "age")))
                 (:instance s260-same-command-contact (path '("core" . "op")))
                 (:instance s260-same-command-contact (path '("core" . "rst_n")))
                 (:instance s260-same-command-contact (path '("core" . "cancel"))))
           :in-theory (union-theories '(s260-core-pin (:e s260-original-name-p) (:e cons)) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-rtl-the-running-exponential-request-is-exactly-the-age-one-lookup
  (b* ((pins (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (request (if (and (equal (acl2::tp-get :age s) 1)
                         (equal (car (acl2::m5d-inflight rom s)) :lut))
                    1 0)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service))
             (equal (s260-port-values (s260-exp-paths *s260-exp-request-port-signals*) pre)
                    (list request 1 0))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                 s260-aligned-transaction-has-a-four-bit-operation
                 s260-running-pre-pins-identify-their-program-point
                 s260-current-source-strobes-from-original-instruction
                 (:instance s260-only-the-exponential-operation-has-request-opcode (op (car (acl2::m5d-inflight rom s))))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-running-exp-control-equivalence-by-contact (pins (list 1 rx)))
                 (:instance s260-exponential-lookup-requests-fire-only-at-age-one (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-compute-edge-permitted-p
                                       (:e equal) (:e bitp) (:e unsigned-byte-p) (:e car) (:e cdr) (:e consp)
                                       car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthmd s260-the-clamped-signed-word-is-a-legal-index
  (let ((idx (max 0 (min 4096 (logext 64 word)))))
    (and (natp idx) (<= idx 4096)))
  :hints (("Goal" :in-theory (enable max min))))

(defthmd s260-a-running-exponential-request-is-legal-with-a-known-clamp-input
  (b* ((pins (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior pins fixed)))
       (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (implies (and (equal (acl2::tp-get :age s) 1)
                                (equal (car (acl2::m5d-inflight rom s)) :lut))
                           (unsigned-byte-p 64 (s260-core-pin "arg0" pre))))
             (and (equal (s260-pin '("core" "exponential" . "rst_n") pre) 1)
                  (equal (s260-pin '("core" "exponential" . "clear_i") pre) 0)
                  (s260-exp-legal-sampled-request-p pre))))
  :hints (("Goal" :do-not '(preprocess)
           :use (stories260k-rtl-the-running-exponential-request-is-exactly-the-age-one-lookup
                 (:instance s260-sampled-exponential-control-ports-are-the-three-pins
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance stories260k-rtl-the-exponential-request-index-clamps-the-signed-sampled-argument
                   (pins (list 1 rx))))
           :in-theory (union-theories '(s260-exp-legal-sampled-request-p bitp (:e bitp)
                                       (:e car) (:e cdr) (:e consp) cons-equal car-cons cdr-cons
                                       s260-the-clamped-signed-word-is-a-legal-index)
                                     (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-a-safe-exponential-sample-clears-the-controller-range-input
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (service (mv-nth 1 (s260-service-rise prior pins fixed))))
    (implies (s260-exp-safe-sample-p pre)
             (equal (s260-core-pin "exp_range" service) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-the-low-exponential-contacts-match-the-core-pins
                 (:instance s260-same-command-contact (path '("core" . "exp_range"))))
           :in-theory (union-theories '(s260-exp-safe-sample-p s260-core-pin s260-pin s260-port-values
                                       (:e s260-original-name-p) (:e s260-child-paths) (:e s260-exp-paths)
                                       (:e consp) (:e car) (:e cdr) (:e cons) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-a-permitted-running-edge-preserves-exponential-safety
  (b* ((fixed (s260-source-configuration))
       (pins (list 1 rx))
       ((mv next pre &) (s260-instrumented-rise prior pins fixed))
       ((mv & service &) (s260-service-rise prior pins fixed))
       ((mv & after &) (s260-instrumented-rise next (list 1 next-rx) fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (s260-exp-safe-sample-p pre)
                  (implies (and (equal (acl2::tp-get :age s) 1)
                                (equal (car (acl2::m5d-inflight rom s)) :lut))
                           (unsigned-byte-p 64 (s260-core-pin "arg0" pre))))
             (s260-exp-safe-sample-p after)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-running-exponential-request-is-legal-with-a-known-clamp-input
                   (fixed (s260-source-configuration)))
                 (:instance stories260k-rtl-exponential-legal-released-requests-preserve-the-safe-sample
                   (pins (list 1 rx)))
                 (:instance stories260k-rtl-the-safe-exponential-sample-carries-to-the-next-released-edge
                   (pins (list 1 rx)) (fixed (s260-source-configuration)) (rx next-rx)))
           :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) car-cons cdr-cons)
                                     (theory 'minimal-theory))))
  :rule-classes nil)
