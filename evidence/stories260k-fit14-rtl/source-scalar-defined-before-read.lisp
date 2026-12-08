(in-package "SV")

(include-book "source-running-scalar-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defthmd s260-marker-step-on-a-scalar-key
 (b* ((tx (acl2::m5d-inflight rom s)))
  (implies (s260-scalar-key-p bank)
    (equal (acl2::s14-word-defined (list bank) (s260-cold-marker-step rom s marks))
       (or (acl2::s14-word-defined (list bank) marks) (s260-writes-this-scratch-key (list bank) tx (acl2::tp-get :age s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-scalar-key-is-a-named-operand s260-transaction-destination-is-a-list s260-transaction-destination-of-current-decode
       (:instance s260-destination-address-bank-survives-resolution (dst (cadar (s260-cold-current-decode s))) (idx (cadr (s260-cold-current-decode s))))
       (:instance s260-marked-probe-after-a-store (addr (list bank)) (dst (nth 2 (acl2::m5d-inflight rom s)))))
     :in-theory (union-theories '(s260-cold-marker-step s260-writes-this-scratch-key acl2::s14-marks-after-instruction acl2::s14-outside-scratch
        s260-destination-address-bank-survives-resolution true-listp (:e true-listp) member-equal eq (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-marked-scalar-read-in-argument-list
 (implies (and (acl2::s14-ready-scratch-args args idx marks) (s260-scalar-key-p (car addr))
        (member-equal addr (strip-cars (acl2::tp-args args idx ram rom tape))))
   (acl2::s14-word-defined addr marks))
 :hints (("Goal" :induct (len args)
    :in-theory (union-theories '(len acl2::s14-ready-scratch-args acl2::tp-args s260-destination-address-bank-survives-resolution
           strip-cars member-equal atom endp (:e s260-scalar-key-p) (:e car) (:e cdr) (:e strip-cars) (:e member-equal)
            car-cons cdr-cons) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use ((:instance s260-scalar-key-is-a-named-operand (bank (car addr))))
      :expand ((acl2::s14-ready-scratch-args args idx marks) (acl2::tp-args args idx ram rom tape))
      :in-theory (union-theories '(s260-destination-address-bank-survives-resolution acl2::s14-outside-scratch
            strip-cars member-equal atom endp (:e s260-scalar-key-p) (:e car) (:e cdr) (:e consp) (:e strip-cars)
            (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-cold-ready-marks-every-direct-scalar-read
 (implies (and (s260-cold-service-cursor s marks) (consp (acl2::tp-get :plan s))
        (s260-scalar-key-p (car addr)) (member-equal addr (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
   (acl2::s14-word-defined addr marks))
 :hints (("Goal" :use ((:instance s260-cold-ready-at-instruction (p (acl2::tp-get :plan s)) (n (nfix (acl2::tp-get :index s))))
        (:instance s260-marked-scalar-read-in-argument-list (args (cddar (s260-cold-current-decode s))) (idx (cadr (s260-cold-current-decode s)))
            (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-cold-service-cursor s260-cold-current-decode acl2::m5d-inflight s260-direct-reads-of-any-unrolled-transaction) (theory 'minimal-theory)))))
(defthmd s260-marked-scalar-is-a-previous-physical-store
 (implies (s260-scalar-key-p bank)
   (iff (acl2::s14-word-defined (list bank) (s260-marks-after-compute pins edge rom s marks))
        (or (s260-last-scalar-store bank pins prior fixed edge rom s) (acl2::s14-word-defined (list bank) marks))))
 :hints (("Goal" :induct (s260-cold-with-state-induction bank pins prior fixed edge rom s marks)
     :in-theory (union-theories '(s260-cold-with-state-induction s260-marks-after-compute s260-last-scalar-store
          s260-marker-step-on-a-scalar-key s260-store-at-scalar-key endp atom) (theory 'minimal-theory)))))

(defthmd s260-direct-scalar-argument-is-the-reference-ram-read
 (implies (and (member-equal pair (acl2::tp-args args idx ram rom tape)) (s260-scalar-key-p (caar pair)))
   (equal (cadr pair) (acl2::tp-read (car pair) ram rom tape)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len acl2::tp-args member-equal atom endp (:e car) (:e cdr) (:e s260-scalar-key-p)
    (:e member-equal) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-scalar-pair-is-among-the-direct-arguments
 (b* ((tx (acl2::tp-transaction dec ram rom tape)))
  (implies (and (s260-scalar-key-p (caar p)) (member-equal p (cadr tx)))
    (member-equal p (acl2::tp-args (cddar dec) (cadr dec) ram rom tape))))
 :hints (("Goal" :do-not-induct t :in-theory (union-theories '(acl2::tp-transaction acl2::member-of-append member-equal eq
      (:e s260-scalar-key-p) (:e car) (:e cdr) (:e consp) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-reference-pair-fields-for-scalar-read
 (b* ((tx (acl2::m5d-inflight rom s)) (addr (car pair)))
  (implies (and (s260-scalar-key-p (car addr)) (member-equal pair (cadr tx)))
     (and (member-equal addr (s260-direct-read-addresses tx))
          (equal (cadr pair) (acl2::tp-read addr (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))))
 :hints (("Goal" :use ((:instance s260-scalar-pair-is-among-the-direct-arguments (p pair) (dec (s260-cold-current-decode s))
                 (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
          (:instance s260-direct-scalar-argument-is-the-reference-ram-read (args (cddar (s260-cold-current-decode s))) (idx (cadr (s260-cold-current-decode s)))
                 (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
          (:instance s260-address-of-an-argument-member (p pair) (args (acl2::tp-args (cddar (s260-cold-current-decode s)) (cadr (s260-cold-current-decode s))
                 (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))))
    :in-theory (union-theories '(acl2::m5d-inflight s260-cold-current-decode s260-direct-reads-of-any-unrolled-transaction) (theory 'minimal-theory)))))

(defthmd s260-named-argument-selects-the-scalar-fetch
 (implies (and bank (member-equal (list bank) addresses)) (s260-first-ordinary-read bank addresses))
 :hints (("Goal" :induct (len addresses) :in-theory (enable s260-first-ordinary-read member-equal))))
(defthmd s260-reference-ram-for-a-named-scalar
 (implies (s260-scalar-key-p bank)
  (equal (acl2::tp-read (list bank) ram rom tape) (acl2::tp-read (list bank) ram nil nil)))
 :hints (("Goal" :use (s260-scalar-key-is-a-named-operand)
  :in-theory (union-theories '(acl2::tp-read member-equal eq (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-scalar-fetch-compares-the-actual-register-to-the-reference-argument
 (b* ((tx (acl2::m5d-inflight rom s)) ((mv & pre post) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) (s260-scalar-key-p bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
        (equal (acl2::tp-get :age s) 0) (equal (car pair) (list bank)) (member-equal pair (cadr tx)))
    (equal (equal (s260-scalar-sampled-word bank t post) (loghead (s260-scalar-width bank) (cadr pair)))
           (s260-scalar-word-agrees bank prior fixed s))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-scalar-key-is-a-named-operand s260-reference-pair-fields-for-scalar-read
      (:instance s260-reference-ram-for-a-named-scalar (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
      (:instance s260-named-argument-selects-the-scalar-fetch (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
      (:instance s260-scalar-register-samples-across-an-edge (operandp nil) (pins (list 1 rx)))
      stories260k-rtl-each-of-the-nine-running-scalars-captures-the-selected-operand-and-stores-only-its-reference-directed-result)
   :in-theory (union-theories '(s260-reference-ram-for-a-named-scalar s260-scalar-word-agrees s260-physical-scalar-bits s260-reference-scalar-bits
        car-cons cdr-cons (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-scalar-fetch-since-a-cold-safe-launch
 (b* ((ending (s260-state-after-pins pins prior fixed)) (model (s260-reference-after-pins pins edge rom s))
      (tx (acl2::m5d-inflight rom model)) (status (s260-last-scalar-store bank pins prior fixed edge rom s))
      ((mv & pre post) (s260-service-rise ending (list 1 fetch-rx) fixed)))
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom) (s260-cold-service-cursor s nil)
     (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s) (consp (acl2::tp-get :plan model))
     (bitp fetch-rx) (s260-compute-edge-permitted-p pre) (equal (acl2::tp-get :age model) 0)
     (s260-scalar-key-p bank) (equal (car pair) (list bank)) (member-equal pair (cadr tx)))
   (and status (equal (equal (s260-scalar-sampled-word bank t post) (loghead (s260-scalar-width bank) (cadr pair))) (eq status :matched)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-cold-physical-and-reference-prefix (marks nil))
    (:instance s260-reference-pair-fields-for-scalar-read (s (s260-reference-after-pins pins edge rom s)))
    (:instance s260-cold-ready-marks-every-direct-scalar-read (addr (list bank)) (s (s260-reference-after-pins pins edge rom s)) (marks (s260-marks-after-compute pins edge rom s nil)))
    (:instance s260-marked-scalar-is-a-previous-physical-store (marks nil)) (:instance s260-starting-cold-marks-are-empty (addr (list bank)))
    s260-scalar-agreement-after-running-history
    (:instance s260-scalar-fetch-compares-the-actual-register-to-the-reference-argument
       (prior (s260-state-after-pins pins prior fixed)) (s (s260-reference-after-pins pins edge rom s)) (rx fetch-rx)))
   :in-theory (union-theories '(s260-apply-last-store eq car-cons cdr-cons) (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-named-scalar-fetch-after-first-step-has-a-preceding-store-and-returns-its-latest-result-bits
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (owner (1+ (len history)))
     (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
     ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)) (ending (s260-state-after-pins segment launched fixed))
     (model (s260-reference-after-pins segment (1+ owner) rom running)) (tx (acl2::m5d-inflight rom model))
     (width (s260-scalar-width bank)) (status (s260-last-scalar-store bank segment launched fixed (1+ owner) rom running))
     (pre (mv-nth 1 (s260-service-rise ending (list 1 fetch-rx) fixed))) (post (mv-nth 2 (s260-service-rise ending (list 1 fetch-rx) fixed))))
   (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset)) (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
       (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running)
       (bitp fetch-rx) (s260-compute-edge-permitted-p pre) (consp (acl2::tp-get :plan model)) (equal (acl2::tp-get :age model) 0)
       (s260-scalar-key-p bank) (equal (car pair) (list bank)) (member-equal pair (cadr tx)))
      (and status (equal (equal (s260-scalar-sampled-word bank t post) (loghead width (cadr pair))) (eq status :matched)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-first-step-establishes-actual-model-agreement s260-first-accepted-step-starts-a-cold-safe-program
       (:instance s260-scalar-fetch-since-a-cold-safe-launch (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history)))) (fixed (s260-source-configuration))))
     :in-theory (union-theories '(eq eql) (theory 'minimal-theory)))) :rule-classes nil)
