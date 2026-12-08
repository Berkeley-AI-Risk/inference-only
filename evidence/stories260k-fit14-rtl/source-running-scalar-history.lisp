(in-package "SV")

(include-book "source-running-scalar-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-scalar-paths (bank operandp) (list (cons "core" (s260-scalar-output-name bank operandp))))
(defund s260-saved-scalar-word (bank operandp prior fixed) (car (s260-register-view (s260-scalar-paths bank operandp) prior fixed)))
(defthmd s260-scalar-register-paths-carry
 (implies (s260-scalar-key-p bank)
   (let ((paths (s260-scalar-paths bank operandp)))
     (and (s260-high-regs-preserved-p paths (cadr (s260-machine)) (car (s260-machine)))
          (s260-low-regs-ignore-rx-p paths (cadr (s260-machine))))))
 :hints (("Goal" :cases ((equal bank :token) (equal bank :ss) (equal bank :den) (equal bank :a) (equal bank :b) (equal bank :c) (equal bank :e) (equal bank :best) (equal operandp nil))
  :in-theory (union-theories '(s260-scalar-paths s260-scalar-key-p s260-scalar-output-name s260-scalar-description member-equal
       (:e assoc-equal) (:e equal) (:e nth) (:e consp) (:e cons) (:e car) (:e cdr) (:e s260-machine)
       (:e s260-high-regs-preserved-p) (:e s260-low-regs-ignore-rx-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-scalar-port-at-one-path
 (equal (s260-port-values (s260-scalar-paths bank operandp) snapshot) (list (s260-scalar-sampled-word bank operandp snapshot)))
 :hints (("Goal" :in-theory (union-theories '(s260-scalar-paths s260-scalar-sampled-word s260-core-pin s260-pin s260-port-values
        endp atom (:e consp) (:e s260-port-values) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-scalar-register-samples-across-an-edge
 (b* (((mv next pre post) (s260-service-rise prior pins fixed)))
   (implies (s260-scalar-key-p bank)
      (and (equal (s260-saved-scalar-word bank operandp next fixed) (s260-scalar-sampled-word bank operandp post))
           (implies (equal (car pins) 1) (equal (s260-scalar-sampled-word bank operandp pre) (s260-saved-scalar-word bank operandp prior fixed))))))
 :hints (("Goal" :use (s260-scalar-register-paths-carry
         (:instance s260-saved-registers-match-last-edge (paths (s260-scalar-paths bank operandp)))
         (:instance s260-released-pre-matches-saved-registers (paths (s260-scalar-paths bank operandp))))
   :in-theory (union-theories '(s260-saved-scalar-word s260-scalar-port-at-one-path car-cons cdr-cons) (theory 'minimal-theory)))))

(defun s260-scalar-destinations-canonical (rows)
 (if (atom rows) t
  (and (or (not (s260-scalar-key-p (caadar rows))) (equal (cadar rows) (list (caadar rows))))
       (s260-scalar-destinations-canonical (cdr rows)))))
(defthmd s260-nth-scalar-destination-canonical
 (let ((dst (cadr (nth pc rows))))
  (implies (and (s260-scalar-destinations-canonical rows) (s260-scalar-key-p (car dst))) (equal dst (list (car dst)))))
 :hints (("Goal" :induct (nth pc rows) :in-theory (union-theories '(s260-scalar-destinations-canonical nth (:e s260-scalar-key-p) endp atom
       (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-resolve-a-single-scalar-name
 (implies (and (s260-scalar-key-p bank) (implies (equal bank (car dst)) (equal (cdr dst) nil)))
   (equal (equal (list bank) (acl2::tp-address dst indices)) (equal bank (car (acl2::tp-address dst indices)))))
 :hints (("Goal" :cases ((equal bank (car dst))) :use (s260-scalar-key-is-a-named-operand)
   :in-theory (union-theories '(acl2::tp-address acl2::tp-indices atom (:e acl2::tp-indices) cons-equal member-equal eq (:e car) (:e cdr) (:e consp)
          (:e s260-scalar-key-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-resolved-scalar-destination-at-site
 (b* ((dst (cadr (s260-address-instruction pc))) (addr (acl2::tp-address dst indices)))
  (implies (s260-scalar-key-p bank) (equal (equal (list bank) addr) (equal bank (car addr)))))
 :hints (("Goal" :use ((:instance s260-nth-scalar-destination-canonical (rows *s14-pc-insns*))
     (:instance s260-resolve-a-single-scalar-name (dst (cadr (s260-address-instruction pc)))))
   :in-theory (union-theories '(s260-address-instruction (:e s260-scalar-destinations-canonical) cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-active-scalar-destination-is-a-singleton-key
 (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)))
  (implies (and (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom))
           (equal (equal (list bank) dst) (equal bank (car dst)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
     (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
     (:instance s260-resolved-scalar-destination-at-site (pc (nth 2 (s260-saved-cursor prior fixed)))
        (indices (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed)) (nth 5 (s260-saved-cursor prior fixed))
                                  (nth 6 (s260-saved-cursor prior fixed)) (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed))))))
    :in-theory (union-theories '(s260-site-transaction-for-cursor (:e bitp)) (theory 'minimal-theory)))))

(defthmd s260-truncate-the-same-scalar-twice
 (implies (natp width)
  (equal (4vec-concat width (4vec-concat width x 0) 0) (4vec-concat width x 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val 2vec))))
(defund s260-physical-scalar-bits (bank prior fixed)
 (4vec-concat (s260-scalar-width bank) (s260-saved-scalar-word bank nil prior fixed) 0))
(defund s260-reference-scalar-bits (bank s)
 (loghead (s260-scalar-width bank) (acl2::tp-read (list bank) (acl2::tp-get :ram s) nil nil)))
(defthmd s260-physical-scalar-on-running-edge
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (equal (s260-physical-scalar-bits bank next fixed)
      (if (s260-writes-this-scratch-key (list bank) tx age) (4vec-concat (s260-scalar-width bank) (s260-core-pin "result" pre) 0)
          (s260-physical-scalar-bits bank prior fixed)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result
     s260-active-scalar-destination-is-a-singleton-key s260-scalar-row-properties
     (:instance s260-scalar-register-samples-across-an-edge (operandp nil) (pins (list 1 rx))))
    :in-theory (union-theories '(s260-physical-scalar-bits s260-writes-this-scratch-key s260-truncate-the-same-scalar-twice
        posp natp eq (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-scalar-on-running-edge
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)) (s260-scalar-key-p bank))
   (equal (s260-reference-scalar-bits bank model)
      (if (s260-writes-this-scratch-key (list bank) tx age)
          (loghead (s260-scalar-width bank) (ifix (nth 3 tx))) (s260-reference-scalar-bits bank s)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-scalar-key-is-a-named-operand s260-transaction-destination-is-a-list s260-running-reference-ram-on-every-store
       (:instance s260-ram-read-after-transaction-write (addr (list bank)) (dst (nth 2 (acl2::m5d-inflight rom s)))
           (value (nth 3 (acl2::m5d-inflight rom s))) (ram (acl2::tp-get :ram s)) (rom nil) (tape nil)))
   :in-theory (union-theories '(s260-reference-scalar-bits s260-writes-this-scratch-key true-listp member-equal
              (:e true-listp) (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-scalar-word-agrees (bank prior fixed s)
 (equal (s260-physical-scalar-bits bank prior fixed) (s260-reference-scalar-bits bank s)))
(defund s260-store-at-scalar-key (bank pre tx age)
 (if (not (s260-writes-this-scratch-key (list bank) tx age)) nil
   (let ((width (s260-scalar-width bank)))
    (if (equal (4vec-concat width (s260-core-pin "result" pre) 0) (loghead width (ifix (nth 3 tx)))) :matched :mismatched))))
(defthmd s260-scalar-store-determines-word-agreement
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
      (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
  (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s))
           (s260-compute-edge-permitted-p pre))
    (equal (s260-scalar-word-agrees bank next fixed model)
           (s260-apply-last-store (s260-store-at-scalar-key bank pre tx age) (s260-scalar-word-agrees bank prior fixed s)))))
 :hints (("Goal" :use (s260-physical-scalar-on-running-edge s260-reference-scalar-on-running-edge)
     :in-theory (union-theories '(s260-core-matches-running-model s260-store-at-scalar-key s260-scalar-word-agrees s260-apply-last-store eq (:e equal))
          (theory 'minimal-theory)))))
(defthmd s260-scalar-store-for-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (model (mv-nth 0 (acl2::tp-cycle p edge rom s))))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s260-scalar-key-p bank)
                (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s)) (s260-compute-edge-permitted-p pre))
    (equal (s260-scalar-word-agrees bank next fixed model)
        (s260-apply-last-store (s260-store-at-scalar-key bank pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s)) (s260-scalar-word-agrees bank prior fixed s)))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-scalar-store-determines-word-agreement (rx (cadr p))))
     :in-theory (union-theories '((:e bitp) eql) (theory 'minimal-theory)))))
(defun s260-last-scalar-store (bank pins prior fixed edge rom s)
 (if (atom pins) nil
  (b* (((mv next pre &) (s260-service-rise prior (car pins) fixed))
       ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
   (or (s260-last-scalar-store bank (cdr pins) next fixed (1+ (nfix edge)) rom model)
       (s260-store-at-scalar-key bank pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s))))))
(defthmd s260-scalar-agreement-after-running-history
 (implies (and (acl2::tp-pins-p pins) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom)
        (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
   (equal (s260-scalar-word-agrees bank (s260-state-after-pins pins prior fixed) fixed (s260-reference-after-pins pins edge rom s))
          (s260-apply-last-store (s260-last-scalar-store bank pins prior fixed edge rom s) (s260-scalar-word-agrees bank prior fixed s))))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
    :in-theory (union-theories '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel s260-state-after-pins
        s260-reference-after-pins s260-ordinary-state-successor s260-last-scalar-store s260-apply-last-store endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
    :use ((:instance s260-first-run-done-at-pair (p (car pins))) (:instance s260-scalar-store-for-pin-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
         (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
         (s260-last-scalar-store bank pins prior fixed edge rom s)
         (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
         (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s)))
         (s260-last-scalar-store bank (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
    :in-theory (union-theories '(s260-ordinary-state-successor s260-last-store-on-appended-edges s260-apply-last-store endp atom eq car-cons cdr-cons cons-equal (:e equal))
       (theory 'minimal-theory)))))

(defthm stories260k-rtl-after-the-first-step-each-scalar-agrees-with-the-reference-bits-exactly-as-determined-by-its-latest-store
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (s260-scalar-key-p bank) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running))
     (equal (s260-scalar-word-agrees bank (s260-state-after-pins segment launched fixed) fixed (s260-reference-after-pins segment (1+ owner) rom running))
        (s260-apply-last-store (s260-last-scalar-store bank segment launched fixed (1+ owner) rom running) (s260-scalar-word-agrees bank launched fixed running)))))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement
      (:instance s260-scalar-agreement-after-running-history (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)
