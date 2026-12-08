(in-package "SV")

(include-book "source-running-scratch-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; The reference RAM is an association list of banks. A proper address splits uniquely into its parent and its final index.
(local (include-book "std/lists/butlast" :dir :system))
(defthmd s260-split-ram-address (implies (and (true-listp addr) (consp addr))
   (equal (append (butlast addr 1) (list (car (last addr)))) addr))
 :hints (("Goal" :induct (len addr) :in-theory (e/d (acl2::butlast-redefinition last binary-append len) (butlast)))))
(defthm s260-split-keys-identify-the-same-ram-word
 (implies (and (true-listp a) (consp a) (true-listp b) (consp b))
    (equal (and (equal (butlast a 1) (butlast b 1)) (equal (car (last a)) (car (last b)))) (equal a b)))
 :rule-classes nil :hints (("Goal" :use ((:instance s260-split-ram-address (addr a)) (:instance s260-split-ram-address (addr b)))
    :in-theory (theory 'minimal-theory))))
(defthmd s260-ram-read-after-transaction-write
 (implies (and (true-listp addr) (consp addr) (true-listp dst) (consp dst)
               (not (member-eq (car addr) '(:rom :tape))))
    (equal (acl2::tp-read addr (acl2::tp-write dst value ram) rom tape)
           (if (equal addr dst) (ifix value) (acl2::tp-read addr ram rom tape))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-split-keys-identify-the-same-ram-word (a addr) (b dst)))
    :in-theory (union-theories '(acl2::tp-read acl2::tp-write s260-bank-read-after-put member-equal eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-engine-ram-on-store-and-completion
 (b* ((model (mv-nth 0 (acl2::tp-engine rom s))) (tx (s260-reference-inflight-transaction rom s)) (age (nfix (acl2::tp-get :age s)))
      (ram (acl2::tp-get :ram s)))
  (equal (acl2::tp-get :ram model)
    (if (equal age (1- (acl2::tp-slot (car tx)))) (acl2::tp-write (nth 2 tx) (nth 3 tx) ram) ram)))
 :hints (("Goal" :do-not '(preprocess)
    :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply s260-reference-inflight-transaction s260-reference-get-after-set
        mv-nth (:e mv-nth) (:e zp) (:e equal) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-reference-ram-on-every-store
 (b* ((model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))) (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (ram (acl2::tp-get :ram s)))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)))
    (equal (acl2::tp-get :ram model) (if (equal age (1- (acl2::tp-slot (car tx)))) (acl2::tp-write (nth 2 tx) (nth 3 tx) ram) ram))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-validated-engine-has-a-plan s260-reference-executes-the-engine-on-any-running-noncancel-clock
       (:instance s260-engine-ram-on-store-and-completion (s (s260-receiving-reference s rx)))
       (:instance s260-valid-reference-uses-the-current-transaction (s (s260-receiving-reference s rx))))
   :in-theory (union-theories '(s260-reference-engine-commutes-with-serial-fields s260-receiving-keeps-engine-field eq (:e equal) natp nfix) (theory 'minimal-theory)))))

(defthmd s260-a-resolved-address-is-a-list
 (and (consp (acl2::tp-address dst idx)) (true-listp (acl2::tp-address dst idx)))
 :hints (("Goal" :in-theory (enable acl2::tp-address))))
(defthmd s260-transaction-destination-is-a-list
 (b* ((dst (nth 2 (acl2::m5d-inflight rom s))))
    (and (consp dst) (true-listp dst)))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-inflight acl2::tp-transaction s260-a-resolved-address-is-a-list s260-run-nth-cons
        (:e binary-+) (:e zp) car-cons cdr-cons eq) (theory 'minimal-theory)))))
(defthmd s260-ordinary-address-forms
 (implies (s260-ordinary-description bank)
   (and (consp (s260-address-from-pins bank a)) (true-listp (s260-address-from-pins bank a))))
 :hints (("Goal" :use (s260-nonempty-ordinary-bank)
    :in-theory (union-theories '(s260-address-from-pins true-listp member-equal eq (:e car) (:e cdr) (:e consp) (:e true-listp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-canonical-key-requirements
 (implies (s260-ordinary-address-p addr)
   (and (consp addr) (true-listp addr) (s260-ordinary-description (car addr))
        (not (member-equal (car addr) '(:rom :tape)))
        (natp (s14-flat-address addr)) (< (s14-flat-address addr) (caddr (s260-ordinary-description (car addr))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-nonempty-ordinary-bank (bank (car addr)))
      (:instance s260-ordinary-address-forms (bank (car addr)) (a (s14-flat-address addr))))
   :in-theory (union-theories '(s260-ordinary-address-p unsigned-byte-p integer-range-p natp member-equal eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-two-canonical-keys-at-a-flat-address
 (implies (and (s260-ordinary-address-p a) (s260-ordinary-address-p b) (equal (car a) (car b)))
    (equal (equal (s14-flat-address a) (s14-flat-address b)) (equal a b)))
 :hints (("Goal" :in-theory (union-theories '(s260-ordinary-address-p) (theory 'minimal-theory)))))
(defthmd s260-canonical-probe-matches-transaction-destination
 (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-ordinary-address-p addr))
   (equal (and (equal (car addr) (car dst)) (equal (s14-flat-address addr) (s14-flat-address dst))) (equal addr dst))))
 :hints (("Goal" :use (s260-canonical-key-requirements s260-live-transaction-has-ordinary-key-geometry
           (:instance s260-two-canonical-keys-at-a-flat-address (a addr) (b (nth 2 (acl2::m5d-inflight rom s)))))
   :in-theory (theory 'minimal-theory))))
(defund s260-source-word-at-key (addr state0) (s260-ordinary-physical-word (car addr) (s14-flat-address addr) state0))
(defund s260-model-word-at-key (addr ram) (loghead (cadr (s260-ordinary-description (car addr))) (acl2::tp-read addr ram nil nil)))
(defund s260-writes-this-scratch-key (addr tx age) (and (equal age (1- (acl2::tp-slot (car tx)))) (equal addr (nth 2 tx))))
(defthmd s260-source-word-at-key-on-running-edge
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre) (s260-ordinary-address-p addr))
     (equal (s260-source-word-at-key addr next)
       (if (s260-writes-this-scratch-key addr tx age)
         (4vec-zero-ext (cadr (s260-ordinary-description (car addr))) (s260-core-pin "result" pre)) (s260-source-word-at-key addr prior)))))
 :hints (("Goal" :use (s260-canonical-key-requirements s260-canonical-probe-matches-transaction-destination
             (:instance s260-result-pins-on-the-ordinary-port (bank (car addr)) (probe (s14-flat-address addr))))
   :in-theory (union-theories '(s260-source-word-at-key s260-writes-this-scratch-key) (theory 'minimal-theory)))))
(defthmd s260-model-word-at-key-on-running-edge
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
  (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s)) (not (s260-reference-cancel-p s)) (s260-ordinary-address-p addr))
     (equal (s260-model-word-at-key addr (acl2::tp-get :ram model))
       (if (s260-writes-this-scratch-key addr tx age)
         (loghead (cadr (s260-ordinary-description (car addr))) (ifix (nth 3 tx))) (s260-model-word-at-key addr (acl2::tp-get :ram s))))))
 :hints (("Goal" :use (s260-canonical-key-requirements s260-transaction-destination-is-a-list s260-running-reference-ram-on-every-store
        (:instance s260-ram-read-after-transaction-write (dst (nth 2 (acl2::m5d-inflight rom s))) (value (nth 3 (acl2::m5d-inflight rom s))) (ram (acl2::tp-get :ram s)) (rom nil) (tape nil)))
   :in-theory (union-theories '(s260-model-word-at-key s260-writes-this-scratch-key) (theory 'minimal-theory)))))

; Track only the writes to one logical key. A later overwrite supersedes the earlier comparison, including an unknown value at launch.
(defund s260-scratch-word-agrees (addr prior s)
 (equal (s260-source-word-at-key addr prior) (s260-model-word-at-key addr (acl2::tp-get :ram s))))
(defund s260-store-at-reference-key (addr pre tx age)
 (if (not (s260-writes-this-scratch-key addr tx age)) nil
   (let ((width (cadr (s260-ordinary-description (car addr)))))
    (if (equal (4vec-zero-ext width (s260-core-pin "result" pre)) (loghead width (ifix (nth 3 tx)))) :matched :mismatched))))
(defund s260-apply-last-store (status old)
 (if status (eq status :matched) old))
(defthmd s260-observed-write-determines-word-agreement
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed))
      (model (mv-nth 0 (acl2::tp-cycle (list 1 rx) edge rom s))))
  (implies (and (bitp rx) (s260-ordinary-address-p addr) (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s))
           (s260-compute-edge-permitted-p pre))
    (equal (s260-scratch-word-agrees addr next model)
           (s260-apply-last-store (s260-store-at-reference-key addr pre tx age) (s260-scratch-word-agrees addr prior s)))))
 :hints (("Goal" :use (s260-source-word-at-key-on-running-edge s260-model-word-at-key-on-running-edge)
     :in-theory (union-theories '(s260-core-matches-running-model s260-store-at-reference-key s260-scratch-word-agrees s260-apply-last-store eq (:e equal))
          (theory 'minimal-theory)))))
(defthmd s260-observed-store-for-binary-pin-pair
 (b* (((mv next pre &) (s260-service-rise prior p fixed)) (model (mv-nth 0 (acl2::tp-cycle p edge rom s))))
  (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s260-ordinary-address-p addr)
                (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s)) (s260-compute-edge-permitted-p pre))
    (equal (s260-scratch-word-agrees addr next model)
        (s260-apply-last-store (s260-store-at-reference-key addr pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s)) (s260-scratch-word-agrees addr prior s)))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-observed-write-determines-word-agreement (rx (cadr p))))
     :in-theory (union-theories '((:e bitp) eql) (theory 'minimal-theory)))))
(defun s260-last-reference-directed-store (addr pins prior fixed edge rom s)
 (if (atom pins) nil
  (b* (((mv next pre &) (s260-service-rise prior (car pins) fixed))
       ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
   (or (s260-last-reference-directed-store addr (cdr pins) next fixed (1+ (nfix edge)) rom model)
       (s260-store-at-reference-key addr pre (acl2::m5d-inflight rom s) (acl2::tp-get :age s))))))
(defthmd s260-last-store-on-appended-edges
 (equal (s260-apply-last-store later (s260-apply-last-store earlier old)) (s260-apply-last-store (or later earlier) old))
 :hints (("Goal" :in-theory (enable s260-apply-last-store))))
(defthmd s260-ordinary-state-successor
 (equal (mv-nth 0 (s260-instrumented-rise prior p fixed)) (mv-nth 0 (s260-service-rise prior p fixed)))
 :hints (("Goal" :use ((:instance stories260k-rtl-internal-probes-extend-both-samples-of-the-same-service-edge (pins p)))
   :in-theory (theory 'minimal-theory))))
(defthmd s260-last-observed-store-characterizes-physical-and-model-word-agreement
 (implies (and (acl2::tp-pins-p pins) (s260-ordinary-address-p addr) (s260-core-matches-running-model prior fixed s rom)
        (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
   (equal (s260-scratch-word-agrees addr (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s))
          (s260-apply-last-store (s260-last-reference-directed-store addr pins prior fixed edge rom s) (s260-scratch-word-agrees addr prior s))))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
    :in-theory (union-theories '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel s260-state-after-pins
        s260-reference-after-pins s260-ordinary-state-successor s260-last-reference-directed-store s260-apply-last-store endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
    :use ((:instance s260-first-run-done-at-pair (p (car pins))) (:instance s260-observed-store-for-binary-pin-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
         (s260-state-after-pins pins prior fixed) (s260-reference-after-pins pins edge rom s)
         (s260-last-reference-directed-store addr pins prior fixed edge rom s)
         (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed)
         (s260-reference-after-pins (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s)))
         (s260-last-reference-directed-store addr (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
    :in-theory (union-theories '(s260-ordinary-state-successor s260-last-store-on-appended-edges s260-apply-last-store endp atom eq car-cons cdr-cons cons-equal (:e equal))
       (theory 'minimal-theory)))))

(defthm stories260k-rtl-after-the-first-step-agreement-of-any-ordinary-scratch-word-is-determined-by-its-last-physical-store
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (s260-ordinary-address-p addr) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running))
     (equal (s260-scratch-word-agrees addr (s260-state-after-pins segment launched fixed) (s260-reference-after-pins segment (1+ owner) rom running))
        (s260-apply-last-store (s260-last-reference-directed-store addr segment launched fixed (1+ owner) rom running) (s260-scratch-word-agrees addr launched running)))))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement
      (:instance s260-last-observed-store-characterizes-physical-and-model-word-agreement (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)
