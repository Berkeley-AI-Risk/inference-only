(in-package "SV")

(include-book "source-opening-model-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-reference-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-bank-access" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-arguments/cursor-arguments" :dir :fit14-source-library :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-template-at-coordinate-p (pc ell pos)
 (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos))) (s260-address-instruction pc)))
(defun s260-template-grid (n)
 (if (zp n) t (let* ((rank (1- n)) (pc (mod rank 104)) (ell (mod (floor rank 104) 5)) (pos (floor rank 520)))
                (and (s260-template-at-coordinate-p pc ell pos) (s260-template-grid (1- n))))))
(defthmd s260-template-grid-member
 (implies (and (natp rank) (natp n) (< rank n) (s260-template-grid n))
   (s260-template-at-coordinate-p (mod rank 104) (mod (floor rank 104) 5) (floor rank 520)))
 :hints (("Goal" :induct (s260-template-grid n) :in-theory (enable s260-template-grid))))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(fgl::def-fgl-thm s260-template-grid-radix
 (implies (and (unsigned-byte-p 7 pc) (< pc 104) (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos))
   (let ((n (+ pc (* 104 ell) (* 520 pos))))
    (and (natp n) (< n 66560) (equal (mod n 104) pc) (equal (mod (floor n 104) 5) ell) (equal (floor n 520) pos))))
 :rule-classes nil)
(defthmd s260-block-template-is-the-source-address-instruction
 (implies (and (acl2::m5d-hardware-coordinate-p pc ell pos limit))
   (equal (nth (acl2::m5d-within-block pc) (cadr (acl2::m5d-source-block pc ell pos))) (s260-address-instruction pc)))
 :hints (("Goal" :use (s260-template-grid-radix (:instance s260-template-grid-member (n 66560) (rank (+ pc (* 104 ell) (* 520 pos)))))
     :in-theory (union-theories '(s260-template-at-coordinate-p acl2::m5d-hardware-coordinate-p unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e s260-template-grid) (:e natp))
            (theory 'minimal-theory)))))

(defund s260-block-counter-env (dims i j k ell pos)
 (list* (cons 'acl2::ell ell) (cons 'acl2::pos pos) (acl2::m5d-loop-bindings dims i j k)))
(defund s260-valid-loop-indexes (dims i j k)
 (and (natp i) (< i (or (car dims) 1)) (natp j) (< j (or (cadr dims) 1)) (natp k) (< k (or (caddr dims) 1))))
(defthmd s260-counters-at-source-block
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (s260-valid-loop-indexes (car (acl2::m5d-source-block pc ell pos)) i j k))
 :hints (("Goal" :in-theory (union-theories '(s260-valid-loop-indexes acl2::m5d-live-coordinate-p acl2::m5d-pc-dim
      (:e eql) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-both-address-environments-denote-the-same-index-bits
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (nfix (acl2::tp-get key (s260-block-counter-env dims i j k ell pos)))
          (nfix (acl2::tp-get key (s260-reference-index-env i j k ell pos)))))
 :hints (("Goal" :cases ((consp dims) (consp (cdr dims)) (consp (cddr dims)))
     :in-theory (enable s260-valid-loop-indexes s260-block-counter-env acl2::m5d-loop-bindings s260-reference-index-env
                 acl2::tp-get pairlis$ assoc-equal natp nfix))))
(defthmd s260-block-index-expression-agrees
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (acl2::tp-index x (s260-block-counter-env dims i j k ell pos))
          (acl2::tp-index x (s260-reference-index-env i j k ell pos))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-index s260-both-address-environments-denote-the-same-index-bits) (theory 'minimal-theory)))))
(defthmd s260-block-index-list-agrees
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (acl2::tp-indices xs (s260-block-counter-env dims i j k ell pos))
          (acl2::tp-indices xs (s260-reference-index-env i j k ell pos))))
 :hints (("Goal" :induct (len xs) :in-theory (union-theories '(acl2::tp-indices s260-block-index-expression-agrees len atom endp) (theory 'minimal-theory)))))
(defthmd s260-block-operand-address-agrees
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (acl2::tp-address addr (s260-block-counter-env dims i j k ell pos))
          (acl2::tp-address addr (s260-reference-index-env i j k ell pos))))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-address s260-block-index-list-agrees) (theory 'minimal-theory)))))
(defthmd s260-block-arguments-agree
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (acl2::tp-args args (s260-block-counter-env dims i j k ell pos) ram rom tape)
          (acl2::tp-args args (s260-reference-index-env i j k ell pos) ram rom tape)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(acl2::tp-args s260-block-operand-address-agrees s260-block-index-expression-agrees len atom endp)
    (theory 'minimal-theory)))))
(defthmd s260-source-position-and-index-select-the-same-transaction
 (implies (s260-valid-loop-indexes dims i j k)
   (equal (acl2::tp-transaction (list ins (s260-block-counter-env dims i j k ell pos)) ram rom tape)
          (acl2::tp-transaction (list ins (s260-reference-index-env i j k ell pos)) ram rom tape)))
 :hints (("Goal" :in-theory (union-theories '(acl2::tp-transaction s260-block-arguments-agree s260-block-operand-address-agrees
         car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-model-transaction-at-source-site (pc i j k ell pos ram rom tape)
 (acl2::tp-transaction (list (s260-address-instruction pc) (s260-reference-index-env i j k ell pos)) ram rom tape))
(defthmd s260-loop-block-and-source-code-select-identical-transactions
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
     (equal (acl2::tp-transaction (acl2::tp-decode (acl2::m5d-source-block pc ell pos) (acl2::m5d-pc-index pc ell pos i j k)) ram rom tape)
            (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)))
 :hints (("Goal" :do-not '(preprocess) :use (s260-counters-at-source-block s260-block-template-is-the-source-address-instruction
     (:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position
        (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
     (:instance s260-source-position-and-index-select-the-same-transaction (dims (car (acl2::m5d-source-block pc ell pos))) (ins (s260-address-instruction pc))))
    :in-theory (union-theories '(s260-block-counter-env s260-model-transaction-at-source-site acl2::m5d-live-coordinate-p) (theory 'minimal-theory)))))

(defthmd s260-source-legal-registers-identify-live-coordinates
 (implies (s14-progress-domain q)
     (and (acl2::m5d-live-coordinate-p (nth 2 q) (nth 3 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (nth 9 q)) (equal (nth 0 q) 1) (equal (nth 1 q) 0)))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance m5d-running-hardware-has-the-source-coordinate (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
     :in-theory (union-theories '(s14-progress-domain s260-progress-vector-fields (:e equal) eql car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-source-logical-coordinate-fields
 (implies (and (equal (nth 0 q) 1) (equal pc (nth 2 q)) (equal age (nth 3 q)) (equal i (nth 4 q)) (equal j (nth 5 q)) (equal k (nth 6 q))
               (equal ell (nth 7 q)) (equal pos (nth 8 q)) (equal limit (nth 9 q)))
    (equal (acl2::m5d-logical-cursor q) (list (acl2::m5d-remaining-plan pc ell pos limit) (acl2::m5d-pc-index pc ell pos i j k) age)))
 :hints (("Goal" :in-theory (union-theories '(acl2::m5d-logical-cursor acl2::m5d-pc-index acl2::m5d-pc-dim acl2::m5d-within-block acl2::m5d-body-width
        (:e eql) (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-measured-counters-identify-the-model-instruction
 (b* ((pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q))
      (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
   (implies (and (s14-progress-domain q) (acl2::m5d-engine-valid rom s)
         (equal (acl2::m5d-reference-cursor s) (acl2::m5d-logical-cursor q)))
      (and (equal age (acl2::tp-get :age s)) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
           (equal (acl2::m5d-inflight rom s) (s260-model-transaction-at-source-site pc i j k ell pos (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-source-legal-registers-identify-live-coordinates s260-validated-engine-has-a-plan
    (:instance s260-source-logical-coordinate-fields (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
    (:instance s260-plan-current-block-from-coordinates (pc (nth 2 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
    (:instance s260-loop-block-and-source-code-select-identical-transactions (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(acl2::m5d-reference-cursor acl2::m5d-inflight acl2::m5d-live-coordinate-p cons-equal
       natp nfix car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-model-transaction-names-its-instruction-op
 (equal (car (s260-model-transaction-at-source-site pc i j k ell pos ram rom tape)) (car (s260-address-instruction pc)))
 :hints (("Goal" :in-theory (union-theories '(s260-model-transaction-at-source-site acl2::tp-transaction car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-progress-opcode-encodes-its-reference-operation
 (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
  (equal (car (s14-progress-decode pc pos)) (s14-op-code (car (s260-address-instruction pc)) *s14-operation-order*)))
 :hints (("Goal" :use (m5d-live-fitted-decode-is-the-actual-cursor-block s260-block-template-is-the-source-address-instruction)
   :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p acl2::m5d-within-block m5d-model-decode-row
          car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-site-transaction-for-cursor (q rom s)
 (s260-model-transaction-at-source-site (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)
                  (acl2::tp-get :ram s) rom (acl2::tp-get :tape s)))
(defthmd s260-opcode-before-rise-at-source-cursor
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)))
  (implies (and (bitp rx) (s14-progress-domain q))
     (equal (s260-core-pin "op" pre) (s14-op-code (car (s260-address-instruction (nth 2 q))) *s14-operation-order*))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
        (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-service-decode-is-the-progress-decode (pins (list 1 rx)))
        (:instance s260-cursor-decode-observables (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
        (:instance s260-progress-opcode-encodes-its-reference-operation (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed)))))
      :in-theory (union-theories '(s260-bit-pins-are-four-state (:e 4vec-p) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)) (tx (acl2::m5d-inflight rom s)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
    (and (equal (s260-core-pin "op" pre) (s14-op-code (car tx) *s14-operation-order*))
         (equal tx (s260-site-transaction-for-cursor q rom s)) (equal (acl2::tp-get :age s) (nth 3 q)))))
 :hints (("Goal" :use (s260-opcode-before-rise-at-source-cursor (:instance s260-measured-counters-identify-the-model-instruction (q (s260-saved-cursor prior fixed)))
     (:instance s260-model-transaction-names-its-instruction-op (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
       (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor) (theory 'minimal-theory)))) :rule-classes nil)
(defthmd s260-source-site-selects-the-nonterminal-memory-update
 (b* ((q (s260-saved-cursor prior fixed)) (tx (s260-site-transaction-for-cursor q rom s)) (age (nth 3 q)) ((mv model effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (not (s260-reference-cancel-p s)) (not commit))
    (and (equal effects (s260-transaction-effects tx age (acl2::tp-get :owner s)))
      (equal (acl2::tp-get :tape model) (acl2::tp-get :tape s))
      (equal (acl2::tp-get :ram model) (if (equal age (1- (acl2::tp-slot (car tx))))
         (acl2::tp-write (nth 2 tx) (nth 3 tx) (acl2::tp-get :ram s)) (acl2::tp-get :ram s))))))
 :hints (("Goal" :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode s260-running-reference-effects-and-storage)
   :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory)))))

(defund s260-encoded-store-age (code) (if (member-equal code '(9 11)) 127 7))
(defthmd s260-encoded-store-age-is-the-model-final-age
 (equal (s260-encoded-store-age (s14-op-code op *s14-operation-order*)) (1- (acl2::tp-slot op)))
 :hints (("Goal" :in-theory (enable s260-encoded-store-age s14-op-code acl2::tp-slot member-equal))))
(defthmd s260-running-controller-issues-and-stores-on-model-ages
 (b* ((q (list 1 0 pc age i j k ell pos limit)) (out (car (s14-progress-row q 91))) (code (car (s14-progress-decode pc pos))))
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
                (unsigned-byte-p 10 j) (unsigned-byte-p 10 k) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (s14-progress-domain q))
    (and (equal (nth 0 out) 1) (equal (nth 1 out) (if (equal age 2) 1 0))
         (equal (nth 2 out) (if (equal age (s260-encoded-store-age code)) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance m5d-live-controller-uses-the-specified-port-words (status 91)))
   :in-theory (union-theories '(s14-progress-domain m5d-expected-active-row s14-control-expected s260-encoded-store-age s14-b
       s260-run-nth-cons s260-progress-vector-fields (:e logbit) (:e unsigned-byte-p) eql eq member-equal (:e equal) (:e consp)
       (:e car) (:e cdr) (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-row-strobes-at-any-measured-tuple
 (b* ((out (car (s14-progress-row q 91))) (age (nth 3 q)) (code (car (s14-progress-decode (nth 2 q) (nth 8 q)))))
  (implies (and (equal q (s260-running-tuple q)) (s14-progress-domain q))
    (and (equal (nth 0 out) 1) (equal (nth 1 out) (if (equal age 2) 1 0))
         (equal (nth 2 out) (if (equal age (s260-encoded-store-age code)) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-running-controller-issues-and-stores-on-model-ages (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
      (:instance s260-domain-contains-typed-counters (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
    :in-theory (union-theories '(s260-running-tuple) (theory 'minimal-theory)))))
(defthm s260-three-observed-controls-in-running-row
 (implies (equal (append (list a b c d e) tail) (append (take 5 obs) other))
    (and (equal a (nth 0 obs)) (equal b (nth 1 obs)) (equal c (nth 2 obs))))
 :rule-classes nil
 :hints (("Goal" :expand ((:free (x) (take 0 x)) (:free (x) (take 1 x)) (:free (x) (take 2 x)) (:free (x) (take 3 x))
           (:free (x) (take 4 x)) (:free (x) (take 5 x)) (:free (x) (nth 0 x)) (:free (x) (nth 1 x)) (:free (x) (nth 2 x)))
    :in-theory (union-theories '(binary-append car-cons cdr-cons cons-equal (:e zp) (:e binary-+) endp atom (:e consp) (:e cdr) (:e car)) (theory 'minimal-theory)))))

(defthmd s260-sampled-first-three-control-signals
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)) (r (car (s14-progress-row q 91))))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
     (and (equal (s260-core-pin "live" pre) (nth 0 r)) (equal (s260-core-pin "issue" pre) (nth 1 r))
       (equal (s260-core-pin "store" pre) (nth 2 r)) (equal (s260-running-tuple q) q))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-carry-source-cursor (pins (list 1 rx)))
      (:instance s260-domain-establishes-running-signals (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (:instance s260-measured-cursor-is-a-tuple (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
      (:instance s260-actual-controls-and-successor-as-one-row (pins (list 1 rx)))
      (:instance s260-three-observed-controls-in-running-row (a (s260-core-pin "live" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (b (s260-core-pin "issue" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
          (c (s260-core-pin "store" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (d (s260-core-pin "tape_read" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))) (e (s260-core-pin "done" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
          (tail (s260-port-values (s260-cursor-outputs t) (mv-nth 2 (s260-service-rise prior (list 1 rx) fixed))))
          (obs (car (s14-progress-row (s260-saved-cursor prior fixed) 91))) (other (cadr (s14-progress-row (s260-saved-cursor prior fixed) 91)))))
     :in-theory (union-theories '(s260-first-five-control-ports s260-bit-pins-are-four-state (:e 4vec-p) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-running-pre-pins-identify-their-program-point
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)))
  (implies (bitp rx)
   (and (equal (s260-core-pin "pc" pre) (nth 2 q)) (equal (s260-core-pin "age" pre) (nth 3 q)))))
 :hints (("Goal" :use ((:instance s260-carry-source-cursor (pins (list 1 rx))))
    :in-theory (union-theories '(s260-core-pin s260-port-values s260-pin (:e s260-cursor-outputs) s260-run-nth-cons (:e zp) (:e binary-+)
        (:e endp) (:e consp) (:e car) (:e cdr) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-current-source-strobes-from-original-instruction
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)) (op (car (s260-address-instruction (nth 2 q)))) (age (nth 3 q)))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
    (and (equal (s260-core-pin "live" pre) 1) (equal (s260-core-pin "issue" pre) (if (equal age 2) 1 0))
         (equal (s260-core-pin "store" pre) (if (equal age (1- (acl2::tp-slot op))) 1 0)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-first-three-control-signals
     (:instance s260-running-row-strobes-at-any-measured-tuple (q (s260-saved-cursor prior fixed)))
     (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
     (:instance s260-progress-opcode-encodes-its-reference-operation (pc (nth 2 (s260-saved-cursor prior fixed))) (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (limit (nth 9 (s260-saved-cursor prior fixed)))))
   :in-theory (union-theories '(s260-encoded-store-age-is-the-model-final-age) (theory 'minimal-theory)))))
(defund s260-current-reference-instruction (s)
 (car (acl2::tp-decode (car (acl2::tp-get :plan s)) (nfix (acl2::tp-get :index s)))))
(defthmd s260-current-reference-instruction-is-the-source-site
 (b* ((pc (nth 2 q)))
   (implies (and (s14-progress-domain q) (acl2::m5d-engine-valid rom s)
        (equal (acl2::m5d-reference-cursor s) (acl2::m5d-logical-cursor q)))
     (equal (s260-current-reference-instruction s) (s260-address-instruction pc))))
 :hints (("Goal" :do-not '(preprocess)
    :use (s260-source-legal-registers-identify-live-coordinates s260-validated-engine-has-a-plan (:instance s260-source-logical-coordinate-fields (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
      (:instance s260-plan-current-block-from-coordinates (pc (nth 2 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
      (:instance s260-block-template-is-the-source-address-instruction (pc (nth 2 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q)))
      (:instance acl2::m5d-literal-m1-decode-uses-the-physical-indices-layer-and-position (acl2::pc (nth 2 q)) (acl2::age (nth 3 q)) (acl2::i (nth 4 q)) (acl2::j (nth 5 q)) (acl2::k (nth 6 q)) (acl2::ell (nth 7 q)) (acl2::pos (nth 8 q)) (acl2::limit (nth 9 q))))
    :in-theory (union-theories '(s260-current-reference-instruction acl2::m5d-reference-cursor acl2::m5d-live-coordinate-p cons-equal
       natp nfix car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-instruction-bank-strobes (ins age store)
 (b* ((op (car ins)) (args (cddr ins)) (fetch (equal age 0)) (indexed (equal age 1)))
  (s260-real-bank-flags *s14-model-banks*
     (append (s14-expected-bank-flags *s14-model-banks* args (caadr ins) fetch (equal store 1))
       (list (s14-b (or (and fetch (s14-uses-bank args :weights)) (and indexed (eq op :embed))))
             (s14-b (and fetch (s14-uses-bank args :rotary))) (s14-b (and fetch (s14-uses-bank args :tape)))
             (s14-b (and indexed (eq op :lut))))))))
(defthmd s260-bank-contract-is-decoded-from-the-program
 (equal (s260-real-bank-flags *s14-model-banks* (s14-contract-flags pc age 1 store))
        (s260-instruction-bank-strobes (s260-address-instruction pc) age store))
 :hints (("Goal" :in-theory (union-theories '(s260-instruction-bank-strobes s260-address-instruction s14-contract-flags eq eql (:e equal)) (theory 'minimal-theory)))))
(defund s260-reference-strobes (s)
 (b* ((ins (s260-current-reference-instruction s)) (op (car ins)) (age (acl2::tp-get :age s))
      (store (if (equal age (1- (acl2::tp-slot op))) 1 0)))
  (list (s14-op-code op *s14-operation-order*) 1 (if (equal age 2) 1 0) store (s260-instruction-bank-strobes ins age store))))
(defund s260-measured-strobes (pre)
 (list (s260-core-pin "op" pre) (s260-core-pin "live" pre) (s260-core-pin "issue" pre) (s260-core-pin "store" pre)
       (s260-port-values (s260-access-outputs) pre)))
(defthmd s260-access-pins-at-source
 (equal (s260-port-values (s260-access-input-paths) pre)
        (list (s260-core-pin "pc" pre) (s260-core-pin "age" pre) (s260-core-pin "live" pre) (s260-core-pin "store" pre)))
 :hints (("Goal" :in-theory (enable s260-core-pin s260-port-values s260-access-input-paths))))
(defthmd s260-running-register-limits-for-bank-strobes
 (implies (s14-progress-domain q) (and (natp (nth 2 q)) (< (nth 2 q) 104) (unsigned-byte-p 7 (nth 3 q))))
 :hints (("Goal" :in-theory (union-theories '(s14-progress-domain s260-progress-vector-fields unsigned-byte-p integer-range-p natp (:e expt))
     (theory 'minimal-theory)))))
(defthmd s260-strobes-for-the-actual-program-counters
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)) (ins (s260-address-instruction (nth 2 q))) (age (nth 3 q)) (store (if (equal age (1- (acl2::tp-slot (car ins)))) 1 0)))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
     (equal (s260-measured-strobes pre)
            (list (s14-op-code (car ins) *s14-operation-order*) 1 (if (equal age 2) 1 0) store (s260-instruction-bank-strobes ins age store)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-running-pre-pins-identify-their-program-point s260-current-source-strobes-from-original-instruction
        s260-opcode-before-rise-at-source-cursor (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
        (:instance stories260k-rtl-read-and-write-strobes-follow-the-decoded-instruction-on-all-104-sites (pins (list 1 rx))))
     :in-theory (union-theories '(s260-measured-strobes s260-access-pins-at-source s260-bit-pins-are-four-state
          s260-bank-contract-is-decoded-from-the-program (:e bitp) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-physical-request-ports-match-the-live-model
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
      (equal (s260-measured-strobes pre) (s260-reference-strobes s))))
 :hints (("Goal" :use (s260-strobes-for-the-actual-program-counters
       (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
       stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
    :in-theory (union-theories '(s260-core-matches-running-model s260-reference-strobes) (theory 'minimal-theory)))))

(defthmd s260-source-and-model-strobes-at-pair
 (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
     (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p (mv-nth 1 (s260-service-rise prior p fixed))))
    (equal (s260-measured-strobes (mv-nth 1 (s260-service-rise prior p fixed))) (s260-reference-strobes s)))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-physical-request-ports-match-the-live-model (rx (cadr p))))
     :in-theory (union-theories '((:e bitp) eql) (theory 'minimal-theory)))))
(defun s260-sampled-work-control-stream (pins prior fixed)
 (if (endp pins) nil
  (b* (((mv next pre &) (s260-service-rise prior (car pins) fixed)))
    (cons (s260-measured-strobes pre) (s260-sampled-work-control-stream (cdr pins) next fixed)))))
(defun s260-reference-work-control-stream (pins edge rom s)
 (if (endp pins) nil
  (b* (((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
    (cons (s260-reference-strobes s) (s260-reference-work-control-stream (cdr pins) (1+ (nfix edge)) rom model)))))
(defthmd s260-source-and-model-work-control-streams
 (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
      (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
  (equal (s260-sampled-work-control-stream pins prior fixed) (s260-reference-work-control-stream pins edge rom s)))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
     :in-theory (union-theories '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel
               s260-sampled-work-control-stream s260-reference-work-control-stream endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use ((:instance s260-first-run-done-at-pair (p (car pins))) (:instance s260-source-and-model-strobes-at-pair (p (car pins))))
    :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
       (s260-sampled-work-control-stream pins prior fixed) (s260-reference-work-control-stream pins edge rom s)
       (s260-sampled-work-control-stream (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed) (s260-reference-work-control-stream (cdr pins) (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
    :in-theory (union-theories '(endp atom car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-on-the-entire-fault-free-first-run-the-opcode-issue-store-and-bank-strobe-streams-equal-the-running-model
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running))
     (equal (s260-sampled-work-control-stream segment launched fixed) (s260-reference-work-control-stream segment (1+ owner) rom running))))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement
      (:instance s260-source-and-model-work-control-streams (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)
