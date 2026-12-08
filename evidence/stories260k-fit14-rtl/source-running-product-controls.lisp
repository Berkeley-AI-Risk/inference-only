(in-package "SV")

(include-book "source-reached-fast-instructions" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-product-slot-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-instruction-trained-product (ins)
 (s14-b (and (eq (car ins) :mac) (eq (car (cadddr ins)) :rom))))
(defund s260-transaction-trained-product (tx)
 (s14-b (and (eq (car tx) :mac) (eq (caar (cadr (cadr tx))) :rom))))
(defthmd s260-progress-decode-selects-the-instructions-trained-multiplier
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
  (equal (nth 6 (s14-progress-decode pc pos)) (s260-instruction-trained-product (s260-address-instruction pc))))
 :hints (("Goal" :do-not '(preprocess) :use (m5d-live-fitted-decode-is-the-actual-cursor-block s260-block-template-is-the-source-address-instruction)
   :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p acl2::m5d-within-block m5d-model-decode-row
          s260-instruction-trained-product eq nth (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-the-seventh-decode-field-is-the-physical-trained-mode
 (equal (nth 6 (s260-port-values (s260-decode-outputs) pre)) (s260-core-pin "use_w10" pre))
 :hints (("Goal" :in-theory (enable s260-port-values s260-core-pin s260-pin))))
(defthmd s260-the-second-resolved-operand-retains-its-rom-bank
 (equal (equal (caar (cadr (acl2::tp-args args env ram rom tape))) :rom) (equal (car (cadr args)) :rom))
 :hints (("Goal" :cases ((consp args) (consp (cdr args)) (consp (cadr args)))
      :expand ((acl2::tp-args args env ram rom tape) (acl2::tp-args (cdr args) env ram rom tape))
      :in-theory (enable acl2::tp-address) :do-not-induct t)))
(defthmd s260-resolving-a-trained-operand-preserves-the-selected-product-mode
 (equal (s260-transaction-trained-product (acl2::tp-transaction (list ins env) ram rom tape)) (s260-instruction-trained-product ins))
 :hints (("Goal" :cases ((eq (car ins) :mac))
  :use ((:instance s260-the-second-resolved-operand-retains-its-rom-bank (args (cddr ins))))
  :in-theory (e/d (s260-transaction-trained-product s260-instruction-trained-product acl2::tp-transaction)
    (acl2::tp-args acl2::tp-address acl2::tp-value acl2::tp-read)) :do-not-induct t)))
(defthmd s260-the-reached-transaction-identifies-the-source-product-lane
 (b* ((sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
    (equal (s260-core-pin "use_w10" sample) (s260-transaction-trained-product (acl2::m5d-inflight rom s)))))
 :hints (("Goal" :do-not '(preprocess) :use (
      (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
      (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-service-decode-is-the-progress-decode (pins (list 1 rx)))
      (:instance s260-cursor-decode-observables (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-the-seventh-decode-field-is-the-physical-trained-mode (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-pin-in-both-machine-samples (path '("core" . "use_w10")) (pins (list 1 rx)))
      (:instance s260-progress-decode-selects-the-instructions-trained-multiplier (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed))))
      stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
   :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor s260-model-transaction-at-source-site
        s260-resolving-a-trained-operand-preserves-the-selected-product-mode s260-core-pin (:e svar) (:e svex-lookup) (:e member-equal) (:e s260-path-keys) (:e s260-machine) (:e car) (:e cdr) (:e cons)
        s260-bit-pins-are-four-state (:e 4vec-p) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-product-transaction-p (tx) (member-eq (car tx) '(:mul :mac :msub)))
(defund s260-product-code (tx) (s14-op-code (car tx) *s14-operation-order*))
(defund s260-product-argument (index tx)
 (if (and (equal index 2) (eq (car tx) :mul)) 0 (cadr (nth index (cadr tx)))))
(defund s260-product-input-widths-p (tx)
 (s260-product-legal (s260-product-code tx) (s260-transaction-trained-product tx) (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx)))
(defthmd s260-product-transaction-has-the-short-numerical-opcode
 (implies (s260-product-transaction-p tx)
    (and (s260-short-op-p (car tx)) (not (eq (car tx) :lut))
         (unsigned-byte-p 4 (s260-product-code tx)) (member-equal (s260-product-code tx) '(5 6 7)) (equal (acl2::tp-slot (car tx)) 8)))
 :hints (("Goal" :in-theory (enable s260-product-transaction-p s260-product-code s260-short-op-p member-equal))))
(defthmd s260-multiplier-arguments-compute-the-transaction-result
 (implies (and (s260-product-transaction-p tx) (s260-fast-specification-shaped-p tx))
  (equal (s260-product-exact-value (s260-product-code tx) (s260-product-argument 0 tx) (s260-product-argument 1 tx) (s260-product-argument 2 tx))
         (nth 3 tx)))
 :hints (("Goal" :cases ((eq (car tx) :mul) (eq (car tx) :mac) (eq (car tx) :msub))
    :in-theory (enable s260-fast-specification-shaped-p s260-product-transaction-p s260-product-exact-value s260-product-code s260-product-argument acl2::tp-value member-equal nth) :do-not-induct t)))
(defthmd s260-product-age-and-live-are-original-clock-contacts
 (b* ((orig (mv-nth 1 (s260-service-rise prior pins fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (and (equal (s260-core-pin "live" snap) (s260-core-pin "live" orig))
       (equal (s260-core-pin "age" snap) (s260-core-pin "age" orig))))
 :hints (("Goal" :use ((:instance s260-pin-in-both-machine-samples (path '("core" . "live"))) (:instance s260-pin-in-both-machine-samples (path '("core" . "age"))))
   :in-theory (union-theories '(s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-the-multiplier-gets-its-real-opcode-age-issue-and-lane-every-running-clock
 (b* ((p (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior p fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior p fixed)))
     (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (equal (s260-pin "clear" pre) 0) (s260-product-transaction-p tx))
    (and (s260-compute-edge-permitted-p pre) (s260-product-control snap age (s260-product-code tx) (s260-transaction-trained-product tx)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-the-reached-transaction-identifies-the-source-product-lane
      s260-running-short-instructions-derive-both-strobes-and-exclude-faults
      s260-current-source-strobes-from-original-instruction s260-running-pre-pins-identify-their-program-point
      stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
      (:instance s260-product-transaction-has-the-short-numerical-opcode (tx (acl2::m5d-inflight rom s)))
      (:instance s260-product-age-and-live-are-original-clock-contacts (pins (list 1 rx)))
      (:instance s260-measured-multiply-mode-follows-the-instruction (pins (list 1 rx))))
    :in-theory (union-theories '(s260-product-control s260-product-code s260-short-issue-status-p s260-core-matches-running-model
         eq eql (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
