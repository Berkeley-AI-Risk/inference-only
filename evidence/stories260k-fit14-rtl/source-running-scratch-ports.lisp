(in-package "SV")

(include-book "source-running-address-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scratch-words" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; Check each indexed instruction against the actual width and depth of its source array, including the 172-entry gate and up arrays.
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(defconst *s260-ordinary-bank-rows*
  (pairlis$ '(:x :n :q :k :v :out :score :prob :max :sum :att :gate :up :logit) *s260-local-arrays*))
(defund s260-ordinary-description (bank) (cdr (assoc-eq bank *s260-ordinary-bank-rows*)))
(defund s260-ordinary-address-p (addr)
 (b* ((bank (car addr)) (row (s260-ordinary-description bank)) (a (s14-flat-address addr)))
   (and row (unsigned-byte-p (cadddr row) a) (< a (caddr row))
        (equal (s260-address-from-pins bank a) addr))))
(defun s260-ordinary-operands-in-range (args idx)
 (if (atom args) t
    (and (implies (s260-ordinary-description (caar args)) (s260-ordinary-address-p (acl2::tp-address (car args) idx)))
         (s260-ordinary-operands-in-range (cdr args) idx))))
(defund s260-site-ordinary-addresses-in-range (pc i j k ell pos)
 (s260-ordinary-operands-in-range (cdr (s260-address-instruction pc)) (s260-reference-index-env i j k ell pos)))
(defun s260-ordinary-geometry-events (pc limit)
 (declare (xargs :measure (nfix (- (nfix limit) (nfix pc)))))
 (if (or (not (natp pc)) (not (natp limit)) (<= limit pc)) nil
   (let ((name (acl2::packn-pos (list 's260-ordinary-geometry-at- pc) 's260-ordinary-address-p)))
    (cons `(local (fgl::def-fgl-thm ,name
         (implies (s14-in-address-domain ,pc i j k ell pos 0 0)
                  (s260-site-ordinary-addresses-in-range ,pc i j k ell pos)) :rule-classes nil))
          (s260-ordinary-geometry-events (1+ pc) limit)))))

(make-event (cons 'progn (s260-ordinary-geometry-events 0 104)))
(defun s260-geometry-cover-events (n)
 (if (zp n) nil
  (let* ((pc (1- n)) (tag 's260-ordinary-address-p)
         (checked (acl2::packn-pos (list 's260-ordinary-geometry-at- pc) tag))
         (this (acl2::packn-pos (list 's260-ordinary-geometry-below- n) tag))
         (prev (acl2::packn-pos (list 's260-ordinary-geometry-below- pc) tag)))
   (cons `(local (defthm ,this
     (implies (and (natp pc) (< pc ,n) (s14-in-address-domain pc i j k ell pos 0 0))
        (s260-site-ordinary-addresses-in-range pc i j k ell pos))
     :hints (("Goal" :cases ((equal pc ,pc)) :use (,checked ,@(if (zp pc) nil (list prev)))
             :in-theory (union-theories '(natp) (theory 'minimal-theory)))) :rule-classes nil))
     (s260-geometry-cover-events pc)))))
(make-event (cons 'progn (reverse (s260-geometry-cover-events 104))))
(defthmd s260-selected-ordinary-operands-are-in-range
 (implies (and (natp pc) (< pc 104) (s14-in-address-domain pc i j k ell pos 0 0))
     (s260-site-ordinary-addresses-in-range pc i j k ell pos))
 :hints (("Goal" :use (s260-ordinary-geometry-below-104) :in-theory (theory 'minimal-theory))))

(defthmd s260-ordinary-read-bank-is-its-storage-name
 (implies (s260-ordinary-description (s14-read-bank addr)) (equal (s14-read-bank addr) (car addr)))
 :hints (("Goal" :in-theory (enable s260-ordinary-description s14-read-bank))))
(defthmd s260-ordinary-argument-has-a-canonical-address
 (implies (and (s260-ordinary-operands-in-range args idx)
               (member-equal addr (strip-cars (acl2::tp-args args idx ram rom tape)))
               (s260-ordinary-description (car addr)))
    (s260-ordinary-address-p addr))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len s260-ordinary-operands-in-range acl2::tp-args s260-destination-address-bank-survives-resolution
     strip-cars member-equal atom endp (:e s260-ordinary-description) (:e consp) (:e car) (:e cdr) (:e strip-cars) (:e member-equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-in-range-operands-cover-head-and-tail
 (implies (s260-ordinary-operands-in-range args idx)
    (and (s260-ordinary-operands-in-range (cdr args) idx)
         (implies (s260-ordinary-description (caar args)) (s260-ordinary-address-p (acl2::tp-address (car args) idx)))))
 :hints (("Goal" :cases ((consp args)) :expand ((s260-ordinary-operands-in-range args idx)) :in-theory (disable s260-ordinary-address-p acl2::tp-address))))
(defthmd s260-running-operand-key-geometry
 (b* ((ins (s260-address-instruction (nth 2 q))) (dst (acl2::tp-address (cadr ins) (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))))
   (implies (s14-progress-domain q)
     (and (implies (s260-ordinary-description (car dst)) (s260-ordinary-address-p dst))
          (implies (and (member-equal addr (strip-cars (s260-site-explicit-arguments q ram rom tape))) (s260-ordinary-description (car addr)))
                   (s260-ordinary-address-p addr)))))
 :hints (("Goal" :use (s260-running-register-limits-for-bank-strobes
      (:instance s260-selected-ordinary-operands-are-in-range (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)))
      (:instance s260-running-counters-satisfy-the-address-domain (token 0) (arg0 0))
      (:instance s260-in-range-operands-cover-head-and-tail (args (cdr (s260-address-instruction (nth 2 q)))) (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))))
      (:instance s260-ordinary-argument-has-a-canonical-address (args (cddr (s260-address-instruction (nth 2 q)))) (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))))
     :expand ((s260-ordinary-operands-in-range (cdr (s260-address-instruction (nth 2 q))) (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))))
     :in-theory (union-theories '(s260-site-explicit-arguments s260-site-ordinary-addresses-in-range s260-destination-address-bank-survives-resolution
        atom endp (:e unsigned-byte-p) (:e s260-ordinary-description) (:e car) (:e cdr) (:e member-equal) (:e strip-cars) acl2::tp-args) (theory 'minimal-theory)))))
(defthmd s260-live-transaction-has-ordinary-key-geometry
 (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
     (and (implies (s260-ordinary-description (car dst)) (s260-ordinary-address-p dst))
          (implies (and (member-equal addr (s260-direct-read-addresses tx)) (s260-ordinary-description (car addr)))
                   (s260-ordinary-address-p addr)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
        (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-running-operand-key-geometry (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor) (theory 'minimal-theory)))))

; Recover a single bank from the shared observation vector. Scalar register banks contribute only the read contact.
(defun s260-selected-request-pair (bank banks flags)
 (if (atom banks) nil
  (let ((arrayp (caddar banks)))
   (if (eq bank (caar banks)) (list (car flags) (if arrayp (cadr flags) 0))
     (s260-selected-request-pair bank (cdr banks) (if arrayp (cddr flags) (cdr flags)))))))
(defthmd s260-selected-request-pair-from-instruction
 (implies (assoc-equal bank banks)
   (equal (s260-selected-request-pair bank banks (s260-real-bank-flags banks (append (s14-expected-bank-flags banks args dst fetch writep) tail)))
      (list (s14-b (and fetch (s14-uses-bank args bank)))
            (s14-b (and writep (caddr (assoc-equal bank banks)) (eq bank dst))))))
 :hints (("Goal" :induct (len banks) :in-theory (union-theories '(len s260-selected-request-pair s260-real-bank-flags s14-expected-bank-flags
     assoc-equal binary-append eq atom endp (:e consp) (:e car) (:e cdr) (:e assoc-equal) (:e binary-append) (:e s14-b) car-cons cdr-cons)
     (theory 'minimal-theory)))))
(defthmd s260-source-array-has-a-read-and-a-write-enable
 (implies (s260-ordinary-description bank)
          (and (assoc-equal bank *s14-model-banks*) (caddr (assoc-equal bank *s14-model-banks*)) (assoc-equal bank *s14-bank-address-ports*)
              (assoc-equal bank *s260-address-shape*) (member-equal (s260-ordinary-description bank) *s260-local-arrays*)))
 :hints (("Goal" :in-theory (enable s260-ordinary-description assoc-equal member-equal))))
(defthmd s260-expected-ordinary-bank-request
 (implies (s260-ordinary-description bank)
     (equal (s260-selected-request-pair bank *s14-model-banks* (s260-instruction-bank-strobes ins age store))
          (list (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank))) (s14-b (and (equal store 1) (eq bank (caadr ins)))))))
 :hints (("Goal" :use (s260-source-array-has-a-read-and-a-write-enable)
   :in-theory (union-theories '(s260-instruction-bank-strobes s260-selected-request-pair-from-instruction eq) (theory 'minimal-theory)))))
(defund s260-ordinary-controls (bank pre)
 (let ((row (s260-port-values (s260-array-port-paths (car (s260-ordinary-description bank))) pre)))
    (list (nth 1 row) (nth 3 row))))
(defund s260-ordinary-address-pair (bank pre)
 (let ((row (s260-port-values (s260-array-port-paths (car (s260-ordinary-description bank))) pre)))
    (list (nth 2 row) (nth 4 row))))
(defthmd s260-physical-enable-selection-is-the-bank-port
 (implies (s260-ordinary-description bank)
   (equal (s260-ordinary-controls bank pre)
          (s260-selected-request-pair bank *s14-model-banks* (s260-port-values (s260-access-outputs) pre))))
 :hints (("Goal" :cases ((equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit))
      :in-theory (union-theories '(s260-ordinary-description assoc-equal s260-ordinary-controls s260-selected-request-pair s260-port-values
                (:e s260-array-port-paths) (:e s260-access-outputs) s260-run-nth-cons (:e assoc-equal) eq atom endp (:e car) (:e cdr)
                (:e consp) (:e zp) (:e binary-+) (:e nth) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-ordinary-port-group-exists-in-the-source
 (implies (s260-ordinary-description bank) (s260-projected-paths-known-p (s260-array-port-paths (car (s260-ordinary-description bank))) (cadr (s260-machine))))
 :hints (("Goal" :cases ((equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit))
     :in-theory (union-theories '(s260-ordinary-description assoc-equal (:e s260-projected-paths-known-p) (:e s260-array-port-paths) (:e s260-machine)
              (:e car) (:e cdr) (:e equal) (:e consp) (:e assoc-equal) endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-ordinary-addresses-belong-to-the-measured-bank
 (implies (s260-ordinary-description bank)
    (equal (s260-ordinary-address-pair bank pre) (cdr (assoc-equal bank (s260-sampled-bank-addresses pre)))))
 :hints (("Goal" :cases ((equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v) (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att) (equal bank :gate) (equal bank :up) (equal bank :logit))
   :in-theory (union-theories '(s260-ordinary-description assoc-equal s260-ordinary-address-pair s260-sampled-bank-addresses s260-bind-addresses s260-port-values
         (:e s260-array-port-paths) (:e s260-address-output-paths) s260-run-nth-cons nthcdr take acons endp atom (:e zp) (:e binary-+) (:e car) (:e cdr) (:e equal)
         (:e consp) (:e assoc-equal) (:e take) (:e nthcdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-ordinary-addresses-at-the-memory-are-the-measured-buses
 (implies (s260-ordinary-description bank)
    (equal (s260-ordinary-address-pair bank (mv-nth 1 (s260-service-rise prior pins fixed)))
          (cdr (assoc-equal bank (s260-sampled-bank-addresses (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))))
 :hints (("Goal" :use (s260-ordinary-port-group-exists-in-the-source
    (:instance s260-original-groups-on-both-edges (paths (s260-array-port-paths (car (s260-ordinary-description bank)))))
    (:instance s260-ordinary-addresses-belong-to-the-measured-bank (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))))
    :in-theory (union-theories '(s260-ordinary-address-pair) (theory 'minimal-theory)))))
(defthmd s260-measured-strobe-equality-determines-bank-flags
 (implies (equal (s260-measured-strobes pre) (s260-reference-strobes s))
   (b* ((ins (s260-current-reference-instruction s)) (age (acl2::tp-get :age s)) (op (car ins))
        (store (if (equal age (1- (acl2::tp-slot op))) 1 0)))
    (equal (s260-port-values (s260-access-outputs) pre) (s260-instruction-bank-strobes ins age store))))
 :hints (("Goal" :in-theory (union-theories '(s260-measured-strobes s260-reference-strobes cons-equal car-cons cdr-cons)
     (theory 'minimal-theory)))))
(defthmd s260-sampled-ordinary-controls-from-live-reference
 (b* ((pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (ins (s260-current-reference-instruction s)) (age (acl2::tp-get :age s)) (op (car ins)))
  (implies (and (bitp rx) (s260-ordinary-description bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (equal (s260-ordinary-controls bank pre) (list (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank)))
      (s14-b (and (equal age (1- (acl2::tp-slot op))) (eq bank (caadr ins))))))))
 :hints (("Goal" :use (s260-physical-request-ports-match-the-live-model
     (:instance s260-measured-strobe-equality-determines-bank-flags (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
     (:instance s260-physical-enable-selection-is-the-bank-port (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-expected-ordinary-bank-request (:e equal) eq) (theory 'minimal-theory)))))

(defun s260-first-ordinary-read (bank addresses)
 (if (atom addresses) nil
   (if (eq (caar addresses) bank) (car addresses) (s260-first-ordinary-read bank (cdr addresses)))))
(defthm s260-nonempty-ordinary-bank
 (implies (s260-ordinary-description bank)
   (and bank (not (member-equal bank '(:weights :rotary :rom :exp :tape :kc :vc)))))
 :rule-classes nil :hints (("Goal" :in-theory (enable s260-ordinary-description member-equal))))
(defthmd s260-template-uses-ordinary-bank
 (implies (s260-ordinary-description bank) (equal (equal (s14-read-bank arg) bank) (equal (car arg) bank)))
 :hints (("Goal" :use (s260-nonempty-ordinary-bank) :in-theory (enable s14-read-bank member-equal))))
(defthmd s260-direct-address-search-finds-source-bank
 (implies (s260-ordinary-description bank)
   (iff (s260-first-ordinary-read bank (strip-cars (acl2::tp-args args idx ram rom tape))) (s14-uses-bank args bank)))
 :hints (("Goal" :induct (len args) :in-theory (union-theories '(len s260-first-ordinary-read s14-uses-bank s260-template-uses-ordinary-bank
      s260-destination-address-bank-survives-resolution (:e s260-ordinary-description) acl2::tp-args strip-cars atom eq endp
      acl2::tp-address (:e car) (:e cdr) (:e strip-cars) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-first-selected-read-is-a-member
 (implies (s260-first-ordinary-read bank addresses)
     (and (member-equal (s260-first-ordinary-read bank addresses) addresses)
          (equal (car (s260-first-ordinary-read bank addresses)) bank)))
 :hints (("Goal" :induct (len addresses) :in-theory (enable s260-first-ordinary-read))))
(defthmd s260-ordinary-transaction-read-and-write-banks
 (b* ((tx (acl2::m5d-inflight rom s)) (ins (s260-current-reference-instruction s)))
   (implies (and (bitp rx) (s260-ordinary-description bank) (s260-core-matches-running-model prior fixed s rom))
      (and (iff (s260-first-ordinary-read bank (s260-direct-read-addresses tx)) (s14-uses-bank (cddr ins) bank))
           (equal (car (nth 2 tx)) (caadr ins)) (equal (car tx) (car ins)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
        (:instance s260-current-reference-instruction-is-the-source-site (q (s260-saved-cursor prior fixed)))
        (:instance s260-model-transaction-names-its-instruction-op (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
        (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor s260-site-explicit-arguments
           s260-destination-address-bank-survives-resolution s260-direct-address-search-finds-source-bank) (theory 'minimal-theory)))))
(defund s260-ordinary-request (bank tx age)
 (list (s14-b (and (equal age 0) (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
       (s14-b (and (equal age (1- (acl2::tp-slot (car tx)))) (eq bank (car (nth 2 tx)))))))
(defthmd s260-ordinary-request-for-decode
 (implies (and (iff (s260-first-ordinary-read bank (s260-direct-read-addresses tx)) (s14-uses-bank (cddr ins) bank))
      (equal (car (nth 2 tx)) (caadr ins)) (equal (car tx) (car ins)))
   (equal (s260-ordinary-request bank tx age)
     (list (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) bank)))
           (s14-b (and (equal age (1- (acl2::tp-slot (car ins)))) (eq bank (caadr ins)))))))
 :hints (("Goal" :do-not '(preprocess) :cases ((equal age 0) (equal age (1- (acl2::tp-slot (car ins)))))
     :in-theory (union-theories '(s260-ordinary-request s14-b eq iff acl2::tp-slot member-equal (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-ordinary-requests-on-the-real-transaction
 (b* ((tx (acl2::m5d-inflight rom s)) (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
   (implies (and (bitp rx) (s260-ordinary-description bank) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
      (equal (s260-ordinary-controls bank pre) (s260-ordinary-request bank tx (acl2::tp-get :age s)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-sampled-ordinary-controls-from-live-reference s260-ordinary-transaction-read-and-write-banks
      (:instance s260-ordinary-request-for-decode (tx (acl2::m5d-inflight rom s)) (ins (s260-current-reference-instruction s)) (age (acl2::tp-get :age s))))
   :in-theory (theory 'minimal-theory))))

(defthmd s260-ordinary-bank-word-address
 (implies (and (s260-ordinary-description bank) (equal (car addr) bank) (s260-ordinary-address-p addr))
   (and (equal (s14-read-bank addr) bank) (equal (s260-flat-read-port addr) (s14-flat-address addr))
        (unsigned-byte-p (cadddr (s260-ordinary-description bank)) (s14-flat-address addr))
        (< (s14-flat-address addr) (caddr (s260-ordinary-description bank)))
        (equal (s260-address-from-pins bank (s14-flat-address addr)) addr)))
 :hints (("Goal" :use (s260-template-uses-ordinary-bank s260-nonempty-ordinary-bank
                       (:instance s260-template-uses-ordinary-bank (arg addr)))
     :in-theory (union-theories '(s260-ordinary-address-p s260-flat-read-port member-equal (:e car) (:e cdr) (:e consp) eq unsigned-byte-p integer-range-p
           unicity-of-1 fix car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-ordinary-address-word-pair-on-running-machine
 (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)) (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
      (row (s260-ordinary-description bank)) (abits (cadddr row)) (depth (caddr row))
      (ports (s260-ordinary-address-pair bank (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
  (implies (and (bitp rx) row (s260-core-matches-running-model prior fixed s rom))
   (and (implies rd (and (equal (car ports) (s14-flat-address rd)) (unsigned-byte-p abits (car ports))
                        (< (car ports) depth) (equal (s260-address-from-pins bank (car ports)) rd)))
        (implies (equal bank (car dst)) (and (equal (cadr ports) (s14-flat-address dst)) (unsigned-byte-p abits (cadr ports))
                       (< (cadr ports) depth) (equal (s260-address-from-pins bank (cadr ports)) dst))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-live-transaction-has-ordinary-key-geometry (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
        (:instance s260-first-selected-read-is-a-member (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
        (:instance stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
        stories260k-rtl-the-physical-array-write-address-is-the-destination-of-the-running-reference-transaction
        s260-source-array-has-a-read-and-a-write-enable
        (:instance s260-ordinary-addresses-at-the-memory-are-the-measured-buses (pins (list 1 rx)))
        (:instance s260-ordinary-bank-word-address (addr (s260-first-ordinary-read bank (s260-direct-read-addresses (acl2::m5d-inflight rom s)))))
        (:instance s260-ordinary-bank-word-address (addr (nth 2 (acl2::m5d-inflight rom s)))))
     :in-theory (theory 'minimal-theory))))

(defund s260-ordinary-physical-word (bank probe state0)
 (let ((row (s260-ordinary-description bank)))
   (s260-memory-word (cadr row) (caddr row) probe (svex-env-lookup (s260-array-memory-key (car row)) state0))))
(defund s260-ordinary-q (bank snapshot)
 (svex-env-lookup (s260-array-q-key (car (s260-ordinary-description bank))) snapshot))
(defthmd s260-ordinary-bank-input-values
 (b* ((row (s260-ordinary-description bank)) (name (car row)) (ports (s260-port-values (s260-array-port-paths name) pre)))
     (equal ports (list (s260-ordinary-q bank pre) (car (s260-ordinary-controls bank pre)) (car (s260-ordinary-address-pair bank pre))
                (cadr (s260-ordinary-controls bank pre)) (cadr (s260-ordinary-address-pair bank pre)) (s260-core-pin "result" pre))))
 :hints (("Goal" :in-theory (enable s260-ordinary-q s260-array-q-key s260-ordinary-controls s260-ordinary-address-pair
          s260-array-port-paths s260-array-fields s260-port-values s260-core-pin s260-pin s260-child-paths nth))))
(defthmd s260-one-scratch-word-on-physical-requests
 (b* ((row (s260-ordinary-description bank)) (w (cadr row)) (depth (caddr row)) (abits (cadddr row))
      ((mv next pre post) (s260-service-rise prior pins fixed))
      (controls (s260-ordinary-controls bank pre)) (re (car controls)) (we (cadr controls))
      (addresses (s260-ordinary-address-pair bank pre)) (ra (car addresses)) (wa (cadr addresses)))
  (implies (and row (natp probe) (< probe depth) (bitp re) (bitp we)
       (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)))
       (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth))))
   (and (equal (s260-ordinary-physical-word bank probe next)
            (if (and (equal we 1) (equal wa probe)) (4vec-zero-ext w (s260-core-pin "result" pre)) (s260-ordinary-physical-word bank probe prior)))
        (equal (s260-ordinary-q bank post)
            (if (equal re 1) (s260-ordinary-physical-word bank ra prior) (4vec-zero-ext w (s260-ordinary-q bank pre)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-source-array-has-a-read-and-a-write-enable
       (:instance s260-ordinary-bank-input-values (pre (mv-nth 1 (s260-service-rise prior pins fixed))))
       (:instance stories260k-rtl-scratch-reads-the-old-word-and-writes-only-the-selected-word (row (s260-ordinary-description bank))))
    :in-theory (union-theories '(s260-ordinary-physical-word s260-ordinary-q car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-selected-scratch-request-bits
 (b* ((req (s260-ordinary-request bank tx age)) (rd (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))
  (and (bitp (car req)) (bitp (cadr req))
       (equal (equal (car req) 1) (if (and (equal age 0) rd) t nil))
       (equal (equal (cadr req) 1) (and (equal age (1- (acl2::tp-slot (car tx)))) (equal bank (car (nth 2 tx)))))))
 :hints (("Goal" :in-theory (union-theories '(s260-ordinary-request acl2::tp-slot member-equal (:e binary-+) (:e car) (:e cdr) (:e consp) s14-b eq (:e bitp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-physical-request-address-pair-on-model-clock
 (b* ((tx (acl2::m5d-inflight rom s)) (row (s260-ordinary-description bank)) (depth (caddr row)) (abits (cadddr row))
      (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (controls (s260-ordinary-controls bank pre)) (addresses (s260-ordinary-address-pair bank pre))
      (re (car controls)) (we (cadr controls)) (ra (car addresses)) (wa (cadr addresses)))
  (implies (and (bitp rx) row (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (and (bitp re) (bitp we)
      (implies (equal re 1) (and (unsigned-byte-p abits ra) (< ra depth)
         (equal ra (s14-flat-address (s260-first-ordinary-read bank (s260-direct-read-addresses tx))))))
      (implies (equal we 1) (and (unsigned-byte-p abits wa) (< wa depth) (equal wa (s14-flat-address (nth 2 tx))))))))
 :hints (("Goal" :use (s260-ordinary-requests-on-the-real-transaction s260-ordinary-address-word-pair-on-running-machine
          (:instance s260-selected-scratch-request-bits (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))))
     :in-theory (theory 'minimal-theory))))

; The core result bus comes from the circuit. The independent transaction determines whether, when and where the source array samples it.
(defthm stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (dst (nth 2 tx)) (read (s260-first-ordinary-read bank (s260-direct-read-addresses tx)))
      (row (s260-ordinary-description bank)) (width (cadr row)) ((mv next pre post) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) row (natp probe) (< probe (caddr row)) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre))
   (and (equal (s260-ordinary-physical-word bank probe next)
          (if (and (equal age (1- (acl2::tp-slot (car tx)))) (equal bank (car dst)) (equal probe (s14-flat-address dst)))
             (4vec-zero-ext width (s260-core-pin "result" pre)) (s260-ordinary-physical-word bank probe prior)))
        (equal (s260-ordinary-q bank post)
          (if (and (equal age 0) read) (s260-ordinary-physical-word bank (s14-flat-address read) prior)
             (4vec-zero-ext width (s260-ordinary-q bank pre)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-ordinary-requests-on-the-real-transaction
       s260-physical-request-address-pair-on-model-clock (:instance s260-one-scratch-word-on-physical-requests (pins (list 1 rx)))
       (:instance s260-selected-scratch-request-bits (tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s))))
   :in-theory (theory 'minimal-theory))) :rule-classes nil)
(defthmd s260-result-pins-on-the-ordinary-port
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (dst (nth 2 tx))
      (row (s260-ordinary-description bank)) ((mv next pre &) (s260-service-rise prior (list 1 rx) fixed)))
  (implies (and (bitp rx) row (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
         (natp probe) (< probe (caddr row)))
   (equal (s260-ordinary-physical-word bank probe next)
          (if (and (equal age (1- (acl2::tp-slot (car tx)))) (equal bank (car dst)) (equal probe (s14-flat-address dst)))
              (4vec-zero-ext (cadr row) (s260-core-pin "result" pre)) (s260-ordinary-physical-word bank probe prior)))))
 :hints (("Goal" :use (stories260k-rtl-on-a-running-clock-the-fourteen-ordinary-arrays-read-and-update-the-words-selected-by-the-reference-transaction)
     :in-theory (theory 'minimal-theory))))
