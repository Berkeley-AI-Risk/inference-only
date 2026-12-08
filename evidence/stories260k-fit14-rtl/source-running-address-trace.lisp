(in-package "SV")

(include-book "source-running-instruction-strobes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

; Each bank address has a small set of input dependencies. Only the embedding and exponential ROM addresses depend on fetched data.
(defund s260-address-keys-for-bank (pc bank)
  (append '("ii" "jj" "kk" "ell" "pos")
          (cond ((eq bank :exp) '("arg0"))
                ((and (eq bank :weights) (equal pc 1)) '("token_operand"))
                (t nil))))
(defun s260-address-row-dependencies-p (pc rows)
 (if (endp rows) t
   (and (subsetp-equal (svexlist-vars (cdar rows)) (s260-address-keys-for-bank pc (caar rows)))
        (s260-address-row-dependencies-p pc (cdr rows)))))
(defun s260-address-program-dependencies-p (n)
 (if (zp n) t
   (and (s260-address-row-dependencies-p (1- n) (nth (1- n) (s260-address-table)))
        (s260-address-program-dependencies-p (1- n)))))
(defthmd s260-checked-address-dependencies-for-the-program
 (s260-address-program-dependencies-p 104)
 :hints (("Goal" :in-theory (union-theories '((:e s260-address-program-dependencies-p)) (theory 'minimal-theory)))))
(defthmd s260-address-program-dependencies-at-pc
 (implies (and (s260-address-program-dependencies-p n) (natp pc) (< pc (nfix n)))
          (s260-address-row-dependencies-p pc (nth pc (s260-address-table))))
 :hints (("Goal" :induct (s260-address-program-dependencies-p n)
          :in-theory (disable s260-address-row-dependencies-p s260-address-table))))
(defthmd s260-address-row-dependencies-at-bank
 (implies (s260-address-row-dependencies-p pc rows)
   (subsetp-equal (svexlist-vars (cdr (assoc-equal bank rows))) (s260-address-keys-for-bank pc bank)))
 :hints (("Goal" :induct (len rows) :in-theory (enable assoc-equal))))
(defthmd s260-physical-address-dependencies-per-bank
 (implies (and (natp pc) (< pc 104))
   (subsetp-equal (svexlist-vars (cdr (assoc-equal bank (nth pc (s260-address-table))))) (s260-address-keys-for-bank pc bank)))
 :hints (("Goal" :use (s260-checked-address-dependencies-for-the-program
     (:instance s260-address-program-dependencies-at-pc (n 104))
     (:instance s260-address-row-dependencies-at-bank (rows (nth pc (s260-address-table)))))
    :in-theory (union-theories '((:e nfix)) (theory 'minimal-theory)))))

; Apply the numeric address theorem to substitute words. Projection onto a selected bank justifies replacing every unused four-state input.
(defthmd s260-address-decode-at-running-cursor
 (implies (and (natp pc) (< pc 104))
  (equal (svexlist-eval (nth pc (s260-decode-table)) (list (cons "pos" pos))) (s14-progress-decode pc pos)))
 :hints (("Goal" :use (s260-checked-running-row-equations s260-decode-equations-on-compiled-row s260-checked-decode-row-dependencies
      (:instance s260-dependencies-on-any-row (rows (s260-decode-table)))
      (:instance s260-single-row-at-position (row (nth pc (s260-decode-table)))))
   :in-theory (union-theories '(s14-progress-decode) (theory 'minimal-theory)))))
(defthmd s260-running-counters-satisfy-the-address-domain
 (b* ((pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)))
  (implies (and (s14-progress-domain q) (unsigned-byte-p 9 token) (unsigned-byte-p 64 arg0))
    (s14-in-address-domain pc i j k ell pos token arg0)))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-address-decode-at-running-cursor (pc (nth 2 q)) (pos (nth 8 q)))
       s260-running-register-limits-for-bank-strobes)
    :in-theory (union-theories '(s14-in-address-domain s14-progress-domain s260-progress-vector-fields (:e s260-decode-table) eql) (theory 'minimal-theory)))))
(defund s260-known-address-input (width word)
 (if (unsigned-byte-p width word) word 0))
(defund s260-bank-address-inputs-ready (pc bank token arg0)
 (and (implies (eq bank :exp) (unsigned-byte-p 64 arg0))
      (implies (and (eq bank :weights) (equal pc 1)) (unsigned-byte-p 9 token))))
(defthmd s260-agree-on-relevant-address-inputs
 (implies (s260-bank-address-inputs-ready pc bank token arg0)
  (equal (svex-env-extract (s260-address-keys-for-bank pc bank) (s260-reference-address-env i j k ell pos token arg0))
         (svex-env-extract (s260-address-keys-for-bank pc bank)
             (s260-reference-address-env i j k ell pos (s260-known-address-input 9 token) (s260-known-address-input 64 arg0)))))
 :hints (("Goal" :in-theory (enable s260-bank-address-inputs-ready s260-address-keys-for-bank s260-reference-address-env s260-known-address-input svex-env-extract svex-env-fastlookup svex-env-lookup))))
(defthmd s260-projected-address-at-selected-bank
 (b* ((row (cdr (assoc-equal bank (nth pc (s260-address-table)))))
      (env (s260-reference-address-env i j k ell pos token arg0))
      (ideal (s260-reference-address-env i j k ell pos (s260-known-address-input 9 token) (s260-known-address-input 64 arg0))))
  (implies (and (natp pc) (< pc 104) (s260-bank-address-inputs-ready pc bank token arg0))
    (equal (svexlist-eval row env) (svexlist-eval row ideal))))
 :hints (("Goal" :use (s260-physical-address-dependencies-per-bank s260-agree-on-relevant-address-inputs
      (:instance svexlist-eval-extract-var-superset (x (cdr (assoc-equal bank (nth pc (s260-address-table))))) (vars (s260-address-keys-for-bank pc bank)) (env (s260-reference-address-env i j k ell pos token arg0)))
      (:instance svexlist-eval-extract-var-superset (x (cdr (assoc-equal bank (nth pc (s260-address-table))))) (vars (s260-address-keys-for-bank pc bank)) (env (s260-reference-address-env i j k ell pos (s260-known-address-input 9 token) (s260-known-address-input 64 arg0)))))
    :in-theory (union-theories '(s260-address-keys-for-bank (:e svarlist-fix) (:e binary-append) eq) (theory 'minimal-theory)))))

(defthmd s260-address-inputs-are-cursor-and-operand-pins
 (let ((q (s260-port-values (s260-cursor-outputs t) pre)))
   (equal (s260-port-values (s260-address-input-paths) pre)
     (list (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (s260-core-pin "token_operand" pre) (s260-core-pin "arg0" pre))))
 :hints (("Goal" :in-theory (enable s260-address-input-paths s260-core-pin s260-pin s260-port-values s260-cursor-outputs nth))))
(defthmd s260-address-inputs-from-the-saved-running-cursor
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (q (s260-saved-cursor prior fixed)))
    (equal (s260-port-values (s260-address-input-paths) pre)
      (list (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (s260-core-pin "token_operand" pre) (s260-core-pin "arg0" pre))))
 :hints (("Goal" :use ((:instance s260-address-inputs-are-cursor-and-operand-pins (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
        (:instance s260-carry-source-cursor (pins (list 1 rx))) (:instance s260-original-groups-on-both-edges (paths (s260-cursor-outputs t)) (pins (list 1 rx))))
    :in-theory (union-theories '((:e s260-cursor-outputs) (:e s260-projected-paths-known-p) (:e s260-machine) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))
(defund s260-sampled-bank-addresses (pre)
 (s260-bind-addresses *s260-address-shape* (s260-port-values (s260-address-output-paths) pre)))
(defund s260-bounded-address-map (pc i j k ell pos token arg0)
 (s260-address-map-values (nth pc (s260-address-table))
    (s260-reference-address-env i j k ell pos (s260-known-address-input 9 token) (s260-known-address-input 64 arg0))))
(defthmd s260-port-values-yield-a-map-of-source-addresses
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
   (implies (and (equal (s260-port-values (s260-address-input-paths) pre) (list pc i j k ell pos token arg0)) (natp pc) (< pc 104))
    (equal (s260-sampled-bank-addresses pre)
       (s260-address-map-values (nth pc (s260-address-table)) (s260-reference-address-env i j k ell pos token arg0)))))
 :hints (("Goal" :use (s260-address-words-on-edge s260-pc-rows-are-complete
     (:instance s260-bind-physical-fields-to-svex-row (shape *s260-address-shape*) (rows (nth pc (s260-address-table))) (env (s260-reference-address-env i j k ell pos token arg0))))
    :in-theory (union-theories '(s260-sampled-bank-addresses) (theory 'minimal-theory)))))
(defthmd s260-bank-selection-ignores-unused-unknown-operands
 (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
  (implies (and (equal (s260-port-values (s260-address-input-paths) pre) (list pc i j k ell pos token arg0)) (natp pc) (< pc 104)
           (s260-bank-address-inputs-ready pc bank token arg0))
   (equal (assoc-equal bank (s260-sampled-bank-addresses pre))
          (assoc-equal bank (s260-bounded-address-map pc i j k ell pos token arg0)))))
 :hints (("Goal" :use (s260-port-values-yield-a-map-of-source-addresses s260-pc-rows-are-complete s260-projected-address-at-selected-bank)
    :in-theory (union-theories '(s260-bounded-address-map s260-good-address-rows-p s260-map-values-lookup) (theory 'minimal-theory)))))
(defthmd s260-known-address-operand-within-bounds
 (implies (natp width) (unsigned-byte-p width (s260-known-address-input width word)))
 :hints (("Goal" :in-theory (enable s260-known-address-input))))
(defthmd s260-running-bounded-address-map-refines-the-reference
 (b* ((pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))
      (map0 (s260-bounded-address-map pc i j k ell pos token arg0)) (idx (s260-reference-index-env i j k ell pos)))
   (implies (s14-progress-domain q)
    (s260-sampled-addresses-ok (s260-address-instruction pc) map0 idx (s260-known-address-input 9 token) i (s260-known-address-input 64 arg0))))
 :hints (("Goal" :use (s260-running-register-limits-for-bank-strobes
        (:instance s260-running-counters-satisfy-the-address-domain (token (s260-known-address-input 9 token)) (arg0 (s260-known-address-input 64 arg0)))
        (:instance s260-rows-implement-sampled-reference-check (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (token (s260-known-address-input 9 token)) (arg0 (s260-known-address-input 64 arg0)))
        (:instance s260-source-address-table-refines-every-reference-read-and-write-address (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (token (s260-known-address-input 9 token)) (arg0 (s260-known-address-input 64 arg0))))
    :in-theory (union-theories '(s260-bounded-address-map s260-known-address-operand-within-bounds (:e natp)) (theory 'minimal-theory)))))

; A direct operand uses the address encoded in the instruction. EMBED and LUT each append one further ROM read after fetching their index.
(defthmd s260-bank-present-in-bound-shape
 (implies (alistp shape) (iff (assoc-equal bank (s260-bind-addresses shape words)) (assoc-equal bank shape)))
 :hints (("Goal" :induct (s260-bind-addresses shape words) :in-theory (enable assoc-equal))))
(defthmd s260-sampled-address-presence
 (iff (assoc-equal bank (s260-sampled-bank-addresses pre)) (assoc-equal bank *s260-address-shape*))
 :hints (("Goal" :use ((:instance s260-bank-present-in-bound-shape (shape *s260-address-shape*) (words (s260-port-values (s260-address-output-paths) pre))))
    :in-theory (union-theories '(s260-sampled-bank-addresses (:e alistp)) (theory 'minimal-theory)))))
(defund s260-address-reference-map-at-sample (q pre)
 (s260-bounded-address-map (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) (s260-core-pin "token_operand" pre) (s260-core-pin "arg0" pre)))
(defthmd s260-running-pin-row-at-bank
 (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (s14-progress-domain q) (s260-bank-address-inputs-ready pc bank (s260-core-pin "token_operand" pre) (s260-core-pin "arg0" pre)))
   (equal (assoc-equal bank (s260-sampled-bank-addresses pre)) (assoc-equal bank (s260-address-reference-map-at-sample q pre)))))
 :hints (("Goal" :use (s260-address-inputs-from-the-saved-running-cursor
      (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
      (:instance s260-bank-selection-ignores-unused-unknown-operands (pins (list 1 rx)) (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (token (s260-core-pin "token_operand" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (arg0 (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))))
    :in-theory (union-theories '(s260-address-reference-map-at-sample) (theory 'minimal-theory)))))
(defun s260-cursor-only-operand-banks (args pc)
 (if (atom args) t
    (let ((bank (s14-read-bank (car args))))
     (and (not (eq bank :exp)) (not (and (eq bank :weights) (equal pc 1)))
          (s260-cursor-only-operand-banks (cdr args) pc)))))
(defun s260-cursor-only-bank-program-p (n)
 (if (zp n) t (and (s260-cursor-only-operand-banks (cddr (s260-address-instruction (1- n))) (1- n)) (s260-cursor-only-bank-program-p (1- n)))))
(defthmd s260-checked-explicit-operand-banks
 (s260-cursor-only-bank-program-p 104)
 :hints (("Goal" :in-theory (union-theories '((:e s260-cursor-only-bank-program-p)) (theory 'minimal-theory)))))
(defthmd s260-explicit-operand-banks-from-checked-program
 (implies (and (s260-cursor-only-bank-program-p n) (natp pc) (< pc (nfix n)))
    (s260-cursor-only-operand-banks (cddr (s260-address-instruction pc)) pc))
 :hints (("Goal" :induct (s260-cursor-only-bank-program-p n) :in-theory (disable s260-cursor-only-operand-banks s260-address-instruction))))
(defthmd s260-explicit-operand-banks-at-source-site
 (implies (and (natp pc) (< pc 104)) (s260-cursor-only-operand-banks (cddr (s260-address-instruction pc)) pc))
 :hints (("Goal" :use (s260-checked-explicit-operand-banks (:instance s260-explicit-operand-banks-from-checked-program (n 104)))
    :in-theory (union-theories '((:e nfix)) (theory 'minimal-theory)))))
(defthmd s260-read-bank-survives-address-resolution
 (implies (consp arg) (equal (s14-read-bank (acl2::tp-address arg idx)) (s14-read-bank arg)))
 :hints (("Goal" :in-theory (enable s14-read-bank acl2::tp-address))))
(defund s260-flat-read-port (addr)
 (* (if (eq (s14-read-bank addr) :rotary) 16 1) (s14-flat-address addr)))
(defthmd s260-reference-address-for-explicit-operand
 (b* ((bank (s14-read-bank addr)))
  (implies (and (s260-sampled-read-addresses-ok args map0 idx) (s260-cursor-only-operand-banks args pc)
      (member-equal addr (strip-cars (acl2::tp-args args idx ram rom tape))) (assoc-equal bank *s260-address-shape*))
   (and (s260-bank-address-inputs-ready pc bank token arg0)
        (implies (assoc-equal bank map0) (equal (cadr (assoc-equal bank map0)) (s260-flat-read-port addr))))))
 :hints (("Goal" :induct (len args)
    :in-theory (union-theories '(s260-sampled-read-addresses-ok s260-cursor-only-operand-banks s260-flat-read-port s260-bank-address-inputs-ready
          acl2::tp-args s260-read-bank-survives-address-resolution len strip-cars member-equal endp atom eq (:e strip-cars) (:e member-equal) (:e consp) (:e s14-read-bank) (:e assoc-equal)
          (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defund s260-site-explicit-arguments (q ram rom tape)
 (acl2::tp-args (cddr (s260-address-instruction (nth 2 q))) (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)) ram rom tape))
(defthmd s260-running-map-for-explicit-arguments
 (b* ((pc (nth 2 q)) (map0 (s260-address-reference-map-at-sample q pre)) (bank (s14-read-bank addr)))
  (implies (and (s14-progress-domain q) (member-equal addr (strip-cars (s260-site-explicit-arguments q ram rom tape)))
           (assoc-equal bank *s260-address-shape*))
    (and (s260-bank-address-inputs-ready pc bank (s260-core-pin "token_operand" pre) (s260-core-pin "arg0" pre))
         (implies (assoc-equal bank map0) (equal (cadr (assoc-equal bank map0)) (s260-flat-read-port addr))))))
 :hints (("Goal" :use (s260-running-register-limits-for-bank-strobes
       (:instance s260-explicit-operand-banks-at-source-site (pc (nth 2 q)))
       (:instance s260-running-bounded-address-map-refines-the-reference (token (s260-core-pin "token_operand" pre)) (arg0 (s260-core-pin "arg0" pre)))
       (:instance s260-reference-address-for-explicit-operand (pc (nth 2 q)) (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))) (args (cddr (s260-address-instruction (nth 2 q))))
          (map0 (s260-address-reference-map-at-sample q pre)) (token (s260-core-pin "token_operand" pre)) (arg0 (s260-core-pin "arg0" pre))))
      :in-theory (union-theories '(s260-sampled-addresses-ok s260-address-reference-map-at-sample s260-site-explicit-arguments) (theory 'minimal-theory)))))
(defthmd s260-running-physical-address-for-explicit-argument
 (b* ((q (s260-saved-cursor prior fixed)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (bank (s14-read-bank addr)))
  (implies (and (s14-progress-domain q) (member-equal addr (strip-cars (s260-site-explicit-arguments q ram rom tape)))
           (assoc-equal bank *s260-address-shape*))
   (equal (cadr (assoc-equal bank (s260-sampled-bank-addresses pre))) (s260-flat-read-port addr))))
 :hints (("Goal" :use ((:instance s260-running-map-for-explicit-arguments (q (s260-saved-cursor prior fixed)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
    (:instance s260-running-pin-row-at-bank (bank (s14-read-bank addr))) (:instance s260-sampled-address-presence (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (bank (s14-read-bank addr))))
   :in-theory (theory 'minimal-theory))))
(defthmd s260-explicit-args-and-final-address-of-transaction
 (b* ((pc (nth 2 q)) (ins (s260-address-instruction pc)) (args (s260-site-explicit-arguments q ram rom tape))
      (tx (s260-model-transaction-at-source-site (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) ram rom tape))
      (extra (case (car ins) (:embed (list :rom :emb 0 (cadar args) (cadadr args)))
                             (:lut (list :rom :exp 0 0 (max 0 (min 4096 (cadar args))))) (otherwise nil))))
   (and (equal (nth 2 tx) (acl2::tp-address (cadr ins) (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q))))
        (equal (strip-cars (cadr tx)) (append (strip-cars args) (if extra (list extra) nil)))))
 :hints (("Goal" :in-theory (union-theories '(s260-model-transaction-at-source-site s260-site-explicit-arguments acl2::tp-transaction acl2::strip-cars-of-append acl2::append-of-nil (:type-prescription strip-cars) acl2::list-fix-when-true-listp s260-run-nth-cons (:e binary-+) (:e zp) endp atom strip-cars (:e consp) (:e strip-cars) eq car-cons cdr-cons) (theory 'minimal-theory))
      :do-not-induct t)))

(defthmd s260-destination-address-bank-survives-resolution
 (equal (car (acl2::tp-address dst idx)) (car dst))
 :hints (("Goal" :in-theory (enable acl2::tp-address))))
(defthmd s260-array-destination-never-needs-an-operand
 (implies (assoc-equal bank *s14-bank-address-ports*) (s260-bank-address-inputs-ready pc bank token arg0))
 :hints (("Goal" :in-theory (enable s260-bank-address-inputs-ready assoc-equal))))
(defthmd s260-source-cursor-selects-the-physical-write-address
 (b* ((q (s260-saved-cursor prior fixed)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))) (ins (s260-address-instruction (nth 2 q))) (dst (acl2::tp-address (cadr ins) (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))) (bank (car dst)))
  (implies (and (s14-progress-domain q) (assoc-equal bank *s14-bank-address-ports*))
    (equal (caddr (assoc-equal bank (s260-sampled-bank-addresses pre))) (s14-flat-address dst))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-running-bounded-address-map-refines-the-reference (q (s260-saved-cursor prior fixed))
          (token (s260-core-pin "token_operand" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (arg0 (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
       (:instance s260-running-pin-row-at-bank (bank (caadr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))))))
    :in-theory (union-theories '(s260-address-reference-map-at-sample s260-sampled-addresses-ok s260-array-destination-never-needs-an-operand
             s260-destination-address-bank-survives-resolution) (theory 'minimal-theory)))))
(defthm stories260k-rtl-the-physical-array-write-address-is-the-destination-of-the-running-reference-transaction
 (b* ((tx (acl2::m5d-inflight rom s)) (dst (nth 2 tx)) (bank (car dst)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
   (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (assoc-equal bank *s14-bank-address-ports*))
     (equal (caddr (assoc-equal bank (s260-sampled-bank-addresses pre))) (s14-flat-address dst))))
 :hints (("Goal" :use (s260-source-cursor-selects-the-physical-write-address stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
          (:instance s260-explicit-args-and-final-address-of-transaction (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
      :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor) (theory 'minimal-theory)))) :rule-classes nil)

(defun s260-before-last-read (xs)
 (if (consp (cdr xs)) (cons (car xs) (s260-before-last-read (cdr xs))) nil))
(defthmd s260-before-indexed-read-recovers-instruction-operands
 (equal (s260-before-last-read (append args (list indexed))) (list-fix args))
 :hints (("Goal" :induct (len args) :in-theory (enable s260-before-last-read list-fix))))
(defund s260-direct-read-addresses (tx)
 (let ((reads (strip-cars (cadr tx))))
    (if (member-eq (car tx) '(:embed :lut)) (s260-before-last-read reads) reads)))
(defthmd s260-running-transaction-original-read-list
 (b* ((tx (s260-model-transaction-at-source-site (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) ram rom tape)))
  (equal (s260-direct-read-addresses tx) (strip-cars (s260-site-explicit-arguments q ram rom tape))))
 :hints (("Goal" :use (s260-explicit-args-and-final-address-of-transaction
         (:instance s260-model-transaction-names-its-instruction-op (pc (nth 2 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q))))
    :in-theory (union-theories '(s260-direct-read-addresses s260-before-indexed-read-recovers-instruction-operands acl2::append-of-nil (:type-prescription strip-cars)
                  acl2::list-fix-when-true-listp member-equal (:e car) (:e cdr) (:e consp) eq car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction
 (b* ((tx (acl2::m5d-inflight rom s)) (bank (s14-read-bank addr)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                (member-equal addr (s260-direct-read-addresses tx)) (assoc-equal bank *s260-address-shape*))
    (equal (cadr (assoc-equal bank (s260-sampled-bank-addresses pre))) (s260-flat-read-port addr))))
 :hints (("Goal" :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
     (:instance s260-running-transaction-original-read-list (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
     (:instance s260-running-physical-address-for-explicit-argument (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor) (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-indexed-layout-p (pc)
 (let* ((ins (s260-address-instruction pc)) (op (car ins)))
    (and (implies (eq op :embed) (and (equal pc 1) (equal (cddr ins) '((:token) acl2::i))))
         (implies (eq op :lut) (equal (cddr ins) '((:a)))))))
(defun s260-indexed-layouts-p (n)
 (if (zp n) t (and (s260-indexed-layout-p (1- n)) (s260-indexed-layouts-p (1- n)))))
(defthmd s260-checked-indexed-layouts
 (s260-indexed-layouts-p 104)
 :hints (("Goal" :in-theory (union-theories '((:e s260-indexed-layouts-p)) (theory 'minimal-theory)))))
(defthmd s260-indexed-layout-at-program-member
 (implies (and (s260-indexed-layouts-p n) (natp pc) (< pc (nfix n))) (s260-indexed-layout-p pc))
 :hints (("Goal" :induct (s260-indexed-layouts-p n) :in-theory (disable s260-indexed-layout-p))))
(defthmd s260-indexed-layout-of-running-instruction
 (implies (and (natp pc) (< pc 104)) (s260-indexed-layout-p pc))
 :hints (("Goal" :use (s260-checked-indexed-layouts (:instance s260-indexed-layout-at-program-member (n 104)))
   :in-theory (union-theories '((:e nfix)) (theory 'minimal-theory)))))
(defthmd s260-coordinate-i-in-the-address-environment
 (equal (acl2::tp-index 'acl2::i (s260-reference-index-env i j k ell pos)) (nfix i))
 :hints (("Goal" :in-theory (enable s260-reference-index-env acl2::tp-get acl2::tp-index))))
(defthmd s260-indexed-site-and-its-explicit-operands
 (b* ((pc (nth 2 q)) (ins (s260-address-instruction pc)) (op (car ins)) (args (s260-site-explicit-arguments q ram rom tape)))
   (implies (s14-progress-domain q)
     (and (implies (eq op :embed) (and (consp args) (equal (cadadr args) (nth 4 q))))
          (implies (eq op :lut) (consp args)))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-running-register-limits-for-bank-strobes
       (:instance s260-indexed-layout-of-running-instruction (pc (nth 2 q)))
       (:instance s260-domain-contains-typed-counters (pc (nth 2 q)) (age (nth 3 q)) (i (nth 4 q)) (j (nth 5 q)) (k (nth 6 q)) (ell (nth 7 q)) (pos (nth 8 q)) (limit (nth 9 q))))
    :in-theory (union-theories '(s260-indexed-layout-p s260-site-explicit-arguments s260-coordinate-i-in-the-address-environment
        s14-progress-domain s260-progress-vector-fields nfix natp unsigned-byte-p integer-range-p eq (:e expt)
         (:type-prescription acl2::tp-args) acl2::tp-args atom (:e consp) (:e car) (:e cdr) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-first-read-before-append
 (implies (consp args) (equal (car (append args more)) (car args)))
 :hints (("Goal" :expand ((append args more)))))
(defthmd s260-final-read-after-indexed-append
 (equal (last (append args (list indexed))) (list indexed))
 :hints (("Goal" :induct (len args) :in-theory (enable binary-append last))))
(defthmd s260-indexed-transaction-address-fields
 (b* ((tx (s260-model-transaction-at-source-site (nth 2 q) (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q) ram rom tape))
      (op (car (s260-address-instruction (nth 2 q)))) (args (s260-site-explicit-arguments q ram rom tape))
      (last-addr (caar (last (cadr tx)))))
  (implies (and (s14-progress-domain q) (member-eq op '(:embed :lut)))
     (and (equal (cadar (cadr tx)) (cadar args))
          (equal last-addr (if (eq op :embed) (list :rom :emb 0 (cadar args) (nth 4 q))
                            (list :rom :exp 0 0 (max 0 (min 4096 (cadar args)))))))))
 :hints (("Goal" :use (s260-indexed-site-and-its-explicit-operands)
    :in-theory (union-theories '(s260-model-transaction-at-source-site acl2::tp-transaction s260-site-explicit-arguments s260-first-read-before-append
       s260-final-read-after-indexed-append eq member-equal (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defthmd s260-physical-indexed-address-depends-only-on-selected-operand
 (b* ((q (s260-saved-cursor prior fixed)) (op (car (s260-address-instruction (nth 2 q)))) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
      (map0 (s260-sampled-bank-addresses pre)) (token (s260-core-pin "token_operand" pre)) (arg0 (s260-core-pin "arg0" pre)))
  (implies (s14-progress-domain q)
   (and (implies (and (eq op :embed) (unsigned-byte-p 9 token))
          (equal (cadr (assoc-equal :weights map0)) (s14-flat-address (list :rom :emb 0 token (nth 4 q)))))
        (implies (and (eq op :lut) (unsigned-byte-p 64 arg0))
          (equal (cadr (assoc-equal :exp map0)) (max 0 (min 4096 (logext 64 arg0))))))))
 :hints (("Goal" :do-not '(preprocess) :use ((:instance s260-running-bounded-address-map-refines-the-reference (q (s260-saved-cursor prior fixed))
          (token (s260-core-pin "token_operand" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (arg0 (s260-core-pin "arg0" (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
       (:instance s260-running-pin-row-at-bank (bank :weights)) (:instance s260-running-pin-row-at-bank (bank :exp)))
    :in-theory (union-theories '(s260-address-reference-map-at-sample s260-sampled-addresses-ok s260-bank-address-inputs-ready s260-known-address-input
             eq (:e equal)) (theory 'minimal-theory)))))
(defthmd s260-exponential-flat-address
 (equal (s14-flat-address (list :rom :exp 0 0 col)) col)
 :hints (("Goal" :in-theory (enable s14-flat-address))))
(defthm stories260k-rtl-the-indexed-rom-pin-uses-the-running-model-address-once-the-selected-operand-arrives
 (b* ((tx (acl2::m5d-inflight rom s)) (op (car tx)) (a (cadar (cadr tx)))
      (expected (s14-flat-address (caar (last (cadr tx))))) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
      (measured (s260-sampled-bank-addresses pre)) (token (s260-core-pin "token_operand" pre)) (arg0 (s260-core-pin "arg0" pre)))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
    (and (implies (and (eq op :embed) (unsigned-byte-p 9 token) (equal token a))
           (equal (cadr (assoc-equal :weights measured)) expected))
         (implies (and (eq op :lut) (unsigned-byte-p 64 arg0) (equal (logext 64 arg0) a))
           (equal (cadr (assoc-equal :exp measured)) expected)))))
 :hints (("Goal" :do-not '(preprocess) :use (stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
      s260-physical-indexed-address-depends-only-on-selected-operand
       (:instance s260-model-transaction-names-its-instruction-op (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed))) (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed))) (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed))) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
       (:instance s260-indexed-transaction-address-fields (q (s260-saved-cursor prior fixed)) (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s))))
    :in-theory (union-theories '(s260-site-transaction-for-cursor s260-core-matches-running-model s260-exponential-flat-address member-equal eq
                        (:e car) (:e cdr) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))) :rule-classes nil)

; Walk both machines on the same input history. The sampled buses come from the instrumented copy of the source edge and its state successor is the service successor.
(defun s260-direct-operand-pins-match (addresses measured)
 (if (atom addresses) t
  (let* ((addr (car addresses)) (bank (s14-read-bank addr)))
   (and (implies (assoc-equal bank *s260-address-shape*) (equal (cadr (assoc-equal bank measured)) (s260-flat-read-port addr)))
        (s260-direct-operand-pins-match (cdr addresses) measured)))))
(defthmd s260-all-direct-operands-are-measured
 (b* ((tx (acl2::m5d-inflight rom s)) (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
   (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (subsetp-equal addresses (s260-direct-read-addresses tx)))
    (s260-direct-operand-pins-match addresses (s260-sampled-bank-addresses pre))))
 :hints (("Goal" :induct (len addresses)
     :in-theory (union-theories '(len s260-direct-operand-pins-match subsetp-equal atom endp) (theory 'minimal-theory)))
   ("Subgoal *1/1" :do-not '(preprocess) :use ((:instance stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction (addr (car addresses))))
     :expand ((s260-direct-operand-pins-match addresses (s260-sampled-bank-addresses (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))) (:free (x) (subsetp-equal addresses x)))
     :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))
(defund s260-model-addresses-at-pins (tx pre)
 (b* ((measured (s260-sampled-bank-addresses pre)) (dest (nth 2 tx)) (bank (car dest))
      (op (car tx)) (a (cadar (cadr tx))) (indexed (s14-flat-address (caar (last (cadr tx)))))
      (token (s260-core-pin "token_operand" pre)) (arg0 (s260-core-pin "arg0" pre)))
  (and (s260-direct-operand-pins-match (s260-direct-read-addresses tx) measured)
       (implies (assoc-equal bank *s14-bank-address-ports*) (equal (caddr (assoc-equal bank measured)) (s14-flat-address dest)))
       (implies (and (eq op :embed) (unsigned-byte-p 9 token) (equal token a)) (equal (cadr (assoc-equal :weights measured)) indexed))
       (implies (and (eq op :lut) (unsigned-byte-p 64 arg0) (equal (logext 64 arg0) a)) (equal (cadr (assoc-equal :exp measured)) indexed)))))
(defthmd s260-all-model-addresses-on-this-clock
 (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom))
    (s260-model-addresses-at-pins (acl2::m5d-inflight rom s) (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
 :hints (("Goal" :use ((:instance s260-all-direct-operands-are-measured (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom s))))
      stories260k-rtl-the-physical-array-write-address-is-the-destination-of-the-running-reference-transaction
      stories260k-rtl-the-indexed-rom-pin-uses-the-running-model-address-once-the-selected-operand-arrives)
      :in-theory (union-theories '(s260-model-addresses-at-pins acl2::subsetp-refl eq) (theory 'minimal-theory)))))
(defthmd s260-all-model-addresses-on-binary-pins
 (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p)) (s260-core-matches-running-model prior fixed s rom))
    (s260-model-addresses-at-pins (acl2::m5d-inflight rom s) (mv-nth 1 (s260-instrumented-rise prior p fixed))))
 :hints (("Goal" :use (s260-binary-pin-is-a-pair (:instance s260-all-model-addresses-on-this-clock (rx (cadr p))))
     :in-theory (union-theories '((:e bitp) eql) (theory 'minimal-theory)))))
(defun s260-running-address-history-p (pins prior fixed edge rom s)
 (if (atom pins) t
  (b* (((mv & pre &) (s260-instrumented-rise prior (car pins) fixed))
       ((mv next & &) (s260-service-rise prior (car pins) fixed))
       ((mv model & &) (acl2::tp-cycle (car pins) edge rom s)))
   (and (s260-model-addresses-at-pins (acl2::m5d-inflight rom s) pre)
        (s260-running-address-history-p (cdr pins) next fixed (1+ (nfix edge)) rom model)))))
(defthmd s260-source-address-history-from-live-machine
 (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
       (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
    (s260-running-address-history-p pins prior fixed edge rom s))
 :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
     :in-theory (union-theories '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel s260-running-address-history-p endp atom) (theory 'minimal-theory)))
   ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins)))
     :use ((:instance s260-first-run-done-at-pair (p (car pins))) (:instance s260-all-model-addresses-on-binary-pins (p (car pins))))
     :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s)
         (s260-running-address-history-p pins prior fixed edge rom s)
         (s260-running-address-history-p (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed (1+ (nfix edge)) rom (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
     :in-theory (union-theories '(endp atom car-cons cdr-cons cons-equal (:e equal)) (theory 'minimal-theory)))))
(defthm stories260k-rtl-on-every-clock-of-the-first-fault-free-run-the-physical-address-pins-select-the-running-model-reads-and-writes
 (b* ((fixed (s260-source-configuration)) (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
      (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed)) (owner (1+ (len history)))
      ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
      ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref)))
  (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
      (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx) (acl2::tp-pins-p segment)
      (s260-compute-segment-p segment launched fixed) (s260-model-without-cancel segment (1+ owner) rom running))
     (s260-running-address-history-p segment launched fixed (1+ owner) rom running)))
 :hints (("Goal" :use (s260-first-step-establishes-actual-model-agreement
      (:instance s260-source-address-history-from-live-machine (pins segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (edge (1+ (1+ (len history))))))
    :in-theory (union-theories '(eql) (theory 'minimal-theory)))) :rule-classes nil)
