; Relate every active scratch-address expression in the immutable M1 program to
; its actual fit14 raw address wires at the low half of the board clock.
(in-package "SV")
(include-book "snapshot-requested-offsets" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-controls" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; Prior state supplies the actual PC and loop indices. Only PC, i, j and k occur in the scratch address equations.
(local (defthmd s14-scratch-single-bit-observation
 (implies (4vec-p high)
  (equal (s14-snapshot-classify-strobes (4vec-concat 1 (s14-snapshot-observation-bit r) high))
    (let ((h (s14-snapshot-classify-strobes high)))
      (if (and (bitp r) (natp h)) (+ r (* 2 h)) :unobserved))))
 :hints (("Goal" :cases ((equal r 0) (equal r 1))
    :in-theory (enable s14-snapshot-classify-strobes s14-snapshot-observation-bit bitp bitops::ash-is-expt-*-x
                       logapp acl2::expt2 4vec-concat 4veclist-p 4vec->upper 4vec->lower 4vec 2vec-p 4vec-p 2vec natp)))))
(local (defthm s14-scratch-packed-addresses-are-four-valued
 (4vec-p (s14-snapshot-record-addresses names pre tail))
 :hints (("Goal" :induct (len names) :in-theory (enable s14-snapshot-record-addresses)))))
(defthmd s14-scratch-address-observation-returns-the-recorded-number
 (equal (s14-snapshot-classify-strobes (s14-snapshot-record-addresses names pre 0)) (s14-probe-word names pre))
 :hints (("Goal" :induct (len names)
  :in-theory (union-theories '((:induction len) s14-snapshot-record-addresses s14-probe-word s14-scratch-single-bit-observation
         s14-scratch-packed-addresses-are-four-valued (:e 4vec-fix) (:e s14-snapshot-classify-strobes))
            (theory 'minimal-theory)))))
(defun s14-scratch-native-low-word (state-key width)
 (svex-call 'partsel (list 0 width (svex-var (make-svar :name state-key :delay 1)))))
(defund s14-scratch-native-index-terms ()
 (list (cons "pc" (s14-scratch-native-low-word '("core" . "pc") 8))
       (cons "i" (s14-scratch-native-low-word '("core" . "weight_ii") 9))
       (cons "j" (s14-scratch-native-low-word '("core" . "weight_jj") 8))
       (cons "kk" (s14-scratch-native-low-word '("core" . "kk") 3))
       (cons "ell" (s14-scratch-native-low-word '("core" . "ell") 3))
       (cons "pos" (s14-scratch-native-low-word "tape_addr" 7))))
(defund s14-scratch-native-types ()
 (list (cons (make-svar :name '("core" . "pc") :delay 1) 255)
       (cons (make-svar :name '("core" . "weight_ii") :delay 1) 511)
       (cons (make-svar :name '("core" . "weight_jj") :delay 1) 255)
       (cons (make-svar :name '("core" . "kk") :delay 1) 7)))
(defund s14-scratch-full-native-rows () (s14-scratch-name-pairs *s14-native-scratch-terms* *s14-scratch-fields*))
(defun s14-scratch-native-port-wires (bank wr)
 (nth (if wr 5 4) (assoc-eq bank (s14-native-strobe-catalog))))
(defund s14-scratch-native-measured-term (bank wr)
 (s14-native-pack-bits (s14-snapshot-address-quality (s14-snapshot-signed-address-pins (s14-scratch-native-port-wires bank wr)))))
(defun s14-scratch-native-counter-expression (bank wr)
 (nth (if wr 2 1) (assoc-eq bank (s14-scratch-full-native-rows))))
(defund s14-scratch-native-expected-term (bank wr)
 (svex-rewrite-top (svex-subst (s14-scratch-native-counter-expression bank wr) (s14-scratch-native-index-terms))))
(defund s14-scratch-native-entry-difference (bank wr)
 (svex-rewrite-top (s14-snapshot-explicit-inequality (s14-scratch-native-measured-term bank wr)
                                                    (s14-scratch-native-expected-term bank wr))))
(defthmd s14-scratch-verified-entry-gives-equal-words
 (implies (and (s14-snapshot-verified-proof (s14-scratch-native-entry-difference bank wr) (s14-scratch-native-types) proof)
               (svex-env-boolmasks-ok env (s14-scratch-native-types)))
   (equal (svex-eval (s14-scratch-native-measured-term bank wr) env)
          (svex-eval (s14-scratch-native-expected-term bank wr) env)))
 :hints (("Goal" :use ((:instance s14-snapshot-verified-miter-is-zero-for-every-board-state
          (term (s14-scratch-native-entry-difference bank wr)) (bools (s14-scratch-native-types)))
       (:instance s14-snapshot-explicit-inequality-correct (left (s14-scratch-native-measured-term bank wr))
                         (right (s14-scratch-native-expected-term bank wr))))
  :in-theory (union-theories '(s14-scratch-native-entry-difference svex-rewrite-top-correct (:e s14-scratch-native-types)
                              (:e svar-boolmasks-p)) (theory 'minimal-theory)) :do-not-induct t)))

; Check an independent four-valued circuit miter at each fitted read and write port.
(defun s14-scratch-native-one-entry (b wr)
 (declare (xargs :mode :program))
 (let* ((m (s14-scratch-native-entry-difference b wr)) (proof (s14-snapshot-checked-region-certificate m (s14-scratch-native-types)))
        (name (acl2::packn-pos (list 's14-scratch-native- b (if wr '-write '-read)) 's14-scratch-native-types)))
   (list 'local
   `(defthm ,name
       (implies (svex-env-boolmasks-ok env (s14-scratch-native-types))
           (equal (svex-eval (s14-scratch-native-measured-term ,b ,wr) env)
                  (svex-eval (s14-scratch-native-expected-term ,b ,wr) env)))
       :hints (("Goal" :use ((:instance s14-scratch-verified-entry-gives-equal-words
                        (bank ,b) (wr ,wr) (proof ',proof)))
          :in-theory (union-theories '((:e s14-scratch-native-entry-difference) (:e s14-scratch-native-types)
             (:e s14-snapshot-verified-proof) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))))
(defun s14-scratch-native-all-entries (banks)
 (declare (xargs :mode :program))
 (if (endp banks) nil (list* (s14-scratch-native-one-entry (car banks) nil) (s14-scratch-native-one-entry (car banks) t)
       (s14-scratch-native-all-entries (cdr banks)))))
(make-event (cons 'progn (s14-scratch-native-all-entries (strip-cars *s14-scratch-fields*))))

; Compose every checked bus with its original signed observer contacts.
(defund s14-scratch-native-bank-names () (strip-cars *s14-scratch-fields*))
(local (defthm s14-scratch-all-routed-addresses-agree
   (implies (and (member-eq bank (s14-scratch-native-bank-names)) (booleanp wr)
                 (svex-env-boolmasks-ok env (s14-scratch-native-types)))
    (and (equal (svex-eval (s14-scratch-native-measured-term bank wr) env) (svex-eval (s14-scratch-native-expected-term bank wr) env))
        (s14-snapshot-address-wires-listed (s14-scratch-native-port-wires bank wr) (cadr (s14-machine-tables)))))
   :hints (("Goal" :cases ((equal wr t) (equal bank :x) (equal bank :n) (equal bank :q) (equal bank :k) (equal bank :v)
     (equal bank :out) (equal bank :score) (equal bank :prob) (equal bank :max) (equal bank :sum) (equal bank :att)
     (equal bank :gate) (equal bank :up) (equal bank :logit))
    :in-theory (union-theories '(booleanp member-equal (:e s14-scratch-native-bank-names)
          (:e s14-scratch-native-port-wires) (:e s14-snapshot-address-wires-listed) (:e s14-machine-tables)
          (:e car) (:e cdr) (:e consp) (:e equal)
          s14-scratch-native-x-read s14-scratch-native-x-write s14-scratch-native-n-read s14-scratch-native-n-write
          s14-scratch-native-q-read s14-scratch-native-q-write s14-scratch-native-k-read s14-scratch-native-k-write
          s14-scratch-native-v-read s14-scratch-native-v-write s14-scratch-native-out-read s14-scratch-native-out-write
          s14-scratch-native-score-read s14-scratch-native-score-write s14-scratch-native-prob-read s14-scratch-native-prob-write
          s14-scratch-native-max-read s14-scratch-native-max-write s14-scratch-native-sum-read s14-scratch-native-sum-write
          s14-scratch-native-att-read s14-scratch-native-att-write s14-scratch-native-gate-read s14-scratch-native-gate-write
          s14-scratch-native-up-read s14-scratch-native-up-write s14-scratch-native-logit-read s14-scratch-native-logit-write) (theory 'minimal-theory)))) :rule-classes nil))
(defthmd s14-actual-fourteen-scratch-banks-read-and-write-at-the-prior-register-indices
 (let* ((env (s14-snapshot-state-env prior rst rx)) (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
  (implies (and (member-eq bank (s14-scratch-native-bank-names)) (booleanp wr)
                (svex-env-boolmasks-ok env (s14-scratch-native-types)))
   (equal (s14-probe-word (s14-scratch-native-port-wires bank wr) pre)
       (s14-snapshot-classify-strobes
          (svex-eval (s14-scratch-native-counter-expression bank wr) (svex-alist-eval (s14-scratch-native-index-terms) env))))))
 :hints (("Goal" :use ((:instance s14-scratch-all-routed-addresses-agree (env (s14-snapshot-state-env prior rst rx)))
       (:instance s14-snapshot-packed-original-signed-addresses-are-the-observed-chip-bits (names (s14-scratch-native-port-wires bank wr)))
       (:instance s14-scratch-address-observation-returns-the-recorded-number (names (s14-scratch-native-port-wires bank wr))
             (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
    :in-theory (union-theories '(s14-scratch-native-measured-term s14-scratch-native-expected-term
            svex-rewrite-top-correct svex-eval-of-svex-subst) (theory 'minimal-theory)) :do-not-induct t)))

; Relate the six-argument M1 address environment to the frozen 104-row table, including the original PC substitution.
(defun s14-scratch-selected-term-index (bank wr layouts)
 (if (endp layouts) 0
   (if (eq bank (caar layouts)) (if wr 1 0) (+ 2 (s14-scratch-selected-term-index bank wr (cdr layouts))))))
(local (defthm s14-scratch-two-terms-per-bank
 (implies (natp k) (equal (nth (+ 2 k) terms) (nth k (cddr terms))))
 :hints (("Goal" :expand ((nth (+ 2 k) terms) (nth (+ 1 k) (cdr terms))) :in-theory (enable natp)))))
(local (defthm s14-scratch-index-is-natural (natp (s14-scratch-selected-term-index bank wr layouts))
 :rule-classes :type-prescription))
(local (defthm s14-scratch-named-port-selects-the-original-term
 (implies (member-equal bank (strip-cars layouts))
   (equal (nth (if wr 2 1) (assoc-equal bank (s14-scratch-name-pairs terms layouts)))
          (nth (s14-scratch-selected-term-index bank wr layouts) terms)))
 :hints (("Goal" :induct (s14-scratch-name-pairs terms layouts)
          :in-theory (enable s14-scratch-name-pairs s14-scratch-selected-term-index strip-cars nth member-equal)))))
(local (defthm s14-scratch-selected-index-in-range
 (implies (member-equal bank (strip-cars layouts))
  (and (natp (s14-scratch-selected-term-index bank wr layouts))
       (< (s14-scratch-selected-term-index bank wr layouts) (* 2 (len layouts)))))
 :hints (("Goal" :induct (len layouts) :in-theory (enable s14-scratch-selected-term-index)))))
(local (defthm s14-scratch-eval-term-index
 (implies (and (natp n) (< n (len terms)))
  (equal (svex-eval (nth n terms) env) (nth n (svexlist-eval terms env))))
 :hints (("Goal" :induct (nth n terms) :in-theory (enable nth svexlist-eval)))))
(defund s14-scratch-unselected-terms () *s14-native-scratch-terms*)
(defund s14-scratch-original-layouts () *s14-scratch-fields*)
(defund s14-scratch-pc-specialized-rows (pc)
 (let* ((indices (list (cons "pc" pc))) (terms (svexlist-rewrite-top (svexlist-compose (s14-scratch-unselected-terms) indices))))
   (s14-scratch-name-pairs terms (s14-scratch-original-layouts))))
(defund s14-scratch-original-pc-table () *s14-native-scratch-addresses*)
(defun s14-scratch-check-all-frozen-address-rows (rows pc)
 (if (endp rows) t
  (and (equal (car rows) (s14-scratch-pc-specialized-rows pc))
       (s14-scratch-check-all-frozen-address-rows (cdr rows) (1+ (nfix pc))))))
(defun s14-scratch-row-pc-induct (n rows pc)
 (if (or (endp rows) (zp n)) pc (s14-scratch-row-pc-induct (1- n) (cdr rows) (1+ (nfix pc)))))
(local (defthm s14-scratch-each-historical-pc-row-is-the-specialized-network
 (implies (and (natp n) (< n (len rows)) (natp pc) (s14-scratch-check-all-frozen-address-rows rows pc))
   (equal (nth n rows) (s14-scratch-pc-specialized-rows (+ pc n))))
 :hints (("Goal" :induct (s14-scratch-row-pc-induct n rows pc) :expand (s14-scratch-check-all-frozen-address-rows rows pc)
          :in-theory (e/d (s14-scratch-check-all-frozen-address-rows nth) (s14-scratch-pc-specialized-rows))))))
(local (defthm s14-scratch-frozen-rows-and-size
 (and (s14-scratch-check-all-frozen-address-rows (s14-scratch-original-pc-table) 0)
      (equal (len (s14-scratch-original-pc-table)) 104)
      (equal (len (s14-scratch-unselected-terms)) 28)
      (equal (len (s14-scratch-original-layouts)) 14)
      (equal (strip-cars (s14-scratch-original-layouts)) (s14-scratch-native-bank-names))
      (equal (s14-scratch-name-pairs (s14-scratch-unselected-terms) (s14-scratch-original-layouts))
             (s14-scratch-full-native-rows)))))
(local (defthm s14-scratch-pc-quote-in-index-environment
 (implies (natp pc) (equal (svex-alist-eval (list (cons "pc" pc)) hw) (list (cons "pc" pc))))
 :hints (("Goal" :in-theory (enable svex-alist-eval svex-eval svar-fix svex-kind svex-quote->val natp 4vec-fix 4vec-p)))))
(local (defthm s14-scratch-zero-plus-program-counter (implies (integerp pos) (equal (+ 0 pos) pos))))
(local (defthmd s14-scratch-pc-row-query-reuses-the-original-ground-encoding
 (implies (and (natp pc) (< pc 104))
  (equal (nth pc (s14-scratch-original-pc-table)) (s14-scratch-pc-specialized-rows pc)))
 :hints (("Goal" :use ((:instance s14-scratch-each-historical-pc-row-is-the-specialized-network
                    (rows (s14-scratch-original-pc-table)) (n pc) (pc 0)))
           :in-theory (union-theories '(s14-scratch-frozen-rows-and-size (:e natp) natp s14-scratch-zero-plus-program-counter)
             (theory 'minimal-theory))))))
(defthmd s14-scratch-frozen-m1-address-function-is-the-original-six-register-network
 (implies (and (natp pc) (< pc 104) (member-eq bank (s14-scratch-native-bank-names)))
   (equal (svex-eval (nth (if wr 2 1) (assoc-eq bank (nth pc (s14-scratch-original-pc-table)))) hw)
          (svex-eval (s14-scratch-native-counter-expression bank wr) (acons "pc" pc hw))))
 :hints (("Goal" :use (s14-scratch-pc-row-query-reuses-the-original-ground-encoding
    (:instance s14-scratch-selected-index-in-range (layouts (s14-scratch-original-layouts)))
    (:instance s14-scratch-named-port-selects-the-original-term (layouts (s14-scratch-original-layouts))
             (terms (s14-scratch-unselected-terms)))
    (:instance s14-scratch-named-port-selects-the-original-term (layouts (s14-scratch-original-layouts))
             (terms (svexlist-rewrite-top (svexlist-compose (s14-scratch-unselected-terms) (list (cons "pc" pc)))))))
    :in-theory (union-theories '(s14-scratch-pc-specialized-rows s14-scratch-native-counter-expression
       s14-scratch-frozen-rows-and-size s14-scratch-eval-term-index len-of-svexlist-rewrite-top len-of-svexlist-compose
       svexlist-eval-of-svexlist-compose svexlist-rewrite-top-correct s14-scratch-pc-quote-in-index-environment
       acons binary-append car-cons cdr-cons (:e binary-*) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not-induct t)))

; Preserve the public unknown code. A numeric M1 word is necessarily a nonnegative physical address.
(local (defthm s14-scratch-address-record-upper-is-nonnegative
 (<= 0 (4vec->upper (s14-snapshot-record-addresses names pre 0)))
 :hints (("Goal" :induct (len names)
    :in-theory (e/d (s14-snapshot-record-addresses 4vec-concat 4vec->upper 4vec 2vec-p logapp)
              (s14-snapshot-observation-bit s14-probe-bit))))
 :rule-classes :linear))
(local (defthm s14-scratch-number-valued-address-is-natural
 (implies (acl2-numberp (s14-snapshot-record-addresses names pre 0)) (natp (s14-snapshot-record-addresses names pre 0)))
 :hints (("Goal" :use (s14-scratch-address-record-upper-is-nonnegative (:instance s14-scratch-packed-addresses-are-four-valued (tail 0)))
  :in-theory (e/d (4vec->upper 4vec-p 2vec-p natp) (s14-snapshot-record-addresses))))))
(defthmd s14-scratch-known-prior-counter-address-is-the-sampled-port-number
 (let* ((env (s14-snapshot-state-env prior rst rx)) (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
        (value (svex-eval (s14-scratch-native-counter-expression bank wr) (svex-alist-eval (s14-scratch-native-index-terms) env))))
  (implies (and (member-eq bank (s14-scratch-native-bank-names)) (booleanp wr)
                (svex-env-boolmasks-ok env (s14-scratch-native-types)) (acl2-numberp value))
    (equal (s14-probe-word (s14-scratch-native-port-wires bank wr) pre) value)))
 :hints (("Goal" :use (s14-actual-fourteen-scratch-banks-read-and-write-at-the-prior-register-indices
       (:instance s14-scratch-all-routed-addresses-agree (env (s14-snapshot-state-env prior rst rx)))
       (:instance s14-snapshot-packed-original-signed-addresses-are-the-observed-chip-bits (names (s14-scratch-native-port-wires bank wr)))
       (:instance s14-scratch-number-valued-address-is-natural (names (s14-scratch-native-port-wires bank wr))
             (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))))
    :in-theory (union-theories '(s14-scratch-native-measured-term s14-scratch-native-expected-term s14-snapshot-classify-strobes
            svex-rewrite-top-correct svex-eval-of-svex-subst) (theory 'minimal-theory)) :do-not-induct t)))
(defund s14-scratch-native-counter-values (env) (svexlist-eval (strip-cdrs (s14-scratch-native-index-terms)) env))
(defun s14-scratch-physical-counter-inputs (p)
 (pairlis$ '("i" "j" "kk" "ell" "pos") (list (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p))))
(defun s14-scratch-logical-counter-inputs (p)
 (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p))))
(local (defthm s14-scratch-actual-native-counter-inputs
 (let ((p (s14-scratch-native-counter-values env)))
  (equal (svex-alist-eval (s14-scratch-native-index-terms) env) (acons "pc" (nth 0 p) (s14-scratch-physical-counter-inputs p))))
 :hints (("Goal" :in-theory (e/d (s14-scratch-native-counter-values s14-scratch-native-index-terms s14-scratch-physical-counter-inputs
         svex-alist-eval svexlist-eval strip-cdrs nth pairlis$ acons) (svex-eval s14-scratch-native-low-word))))))
(local (defthm s14-scratch-bank-is-in-compiled-row
 (implies (member-equal bank (strip-cars layouts)) (assoc-equal bank (s14-scratch-name-pairs terms layouts)))
 :hints (("Goal" :induct (s14-scratch-name-pairs terms layouts)
         :in-theory (enable s14-scratch-name-pairs strip-cars member-equal)))))
(local (defthmd s14-scratch-bank-appears-at-every-legal-pc
 (implies (and (natp pc) (< pc 104) (member-eq bank (s14-scratch-native-bank-names)))
     (assoc-eq bank (nth pc (s14-scratch-original-pc-table))))
 :hints (("Goal" :use (s14-scratch-pc-row-query-reuses-the-original-ground-encoding)
   :in-theory (union-theories '(s14-scratch-pc-specialized-rows s14-scratch-frozen-rows-and-size
                         s14-scratch-bank-is-in-compiled-row) (theory 'minimal-theory))))))

; Use the mathematical tp-address of each real source and destination instruction operand.
(defun s14-scratch-operating-domain (p)
 (and (natp (nth 0 p)) (< (nth 0 p) 104)
      (s14-in-address-domain (nth 0 p) (nth 1 p) (nth 2 p) (nth 3 p) (nth 4 p) (nth 5 p) 0 0)))
(local (defthm s14-scratch-fitted-port-for-a-number-valued-pc-row
 (let* ((env (s14-snapshot-state-env prior rst rx)) (p (s14-scratch-native-counter-values env)) (pc (nth 0 p))
        (value (svex-eval (nth (if wr 2 1) (assoc-eq bank (nth pc (s14-scratch-original-pc-table))))
                         (s14-scratch-physical-counter-inputs p))))
  (implies (and (member-eq bank (s14-scratch-native-bank-names)) (booleanp wr) (svex-env-boolmasks-ok env (s14-scratch-native-types))
                (natp pc) (< pc 104) (acl2-numberp value))
    (equal (s14-probe-word (s14-scratch-native-port-wires bank wr) (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) value)))
 :hints (("Goal" :use (s14-scratch-known-prior-counter-address-is-the-sampled-port-number
       (:instance s14-scratch-frozen-m1-address-function-is-the-original-six-register-network
         (pc (nth 0 (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))))
         (hw (s14-scratch-physical-counter-inputs (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))))))
      :in-theory (union-theories '(s14-scratch-actual-native-counter-inputs) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-scratch-original-operand-is-number-valued
 (implies (not (eq (car arg) :rom)) (acl2-numberp (s14-flat-address (acl2::tp-address arg locals))))
 :hints (("Goal" :in-theory (e/d (s14-flat-address acl2::tp-address) (acl2::tp-indices))))))
(local (defthm s14-scratch-read-role-is-an-ordinary-input
 (implies (member-eq (s14-read-bank arg) (s14-scratch-native-bank-names))
  (and (not (eq (car arg) :rom)) (not (eq (s14-read-bank arg) :rotary))))
 :hints (("Goal" :in-theory (enable s14-scratch-native-bank-names s14-read-bank)))))
(local (defthm s14-scratch-write-role-is-an-ordinary-destination
 (implies (member-eq bank (s14-scratch-native-bank-names)) (not (eq bank :rom)))
 :hints (("Goal" :in-theory (enable s14-scratch-native-bank-names)))))
(local (defthmd s14-scratch-reference-read-matches-at-projected-point
 (let* ((pc (nth 0 p)) (bank (s14-read-bank arg)) (value (s14-flat-address (acl2::tp-address arg (s14-scratch-logical-counter-inputs p)))))
  (implies (and (s14-scratch-operating-domain p) (member-eq bank (s14-scratch-native-bank-names))
                (member-equal arg (cddr (nth pc *s14-pc-insns*))))
    (and (acl2-numberp value)
         (equal (svex-eval (cadr (assoc-eq bank (nth pc (s14-scratch-original-pc-table)))) (s14-scratch-physical-counter-inputs p)) value))))
 :hints (("Goal" :use (s14-scratch-read-role-is-an-ordinary-input (:instance s14-fitted-scratch-read-pins-address-the-real-instruction-argument
     (pc (nth 0 p)) (i (nth 1 p)) (j (nth 2 p)) (k (nth 3 p)) (ell (nth 4 p)) (pos (nth 5 p)) (token 0) (arg0 0))
     (:instance s14-scratch-bank-appears-at-every-legal-pc (bank (s14-read-bank arg)) (pc (nth 0 p))))
  :in-theory (union-theories '(s14-scratch-operating-domain s14-scratch-logical-counter-inputs s14-scratch-physical-counter-inputs
       s14-scratch-original-pc-table s14-scratch-original-operand-is-number-valued (:e s14-scratch-native-bank-names) (:e member-equal))
          (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd s14-scratch-reference-write-matches-at-projected-point
 (let* ((pc (nth 0 p)) (dst (cadr (nth pc *s14-pc-insns*))) (bank (car dst))
        (value (s14-flat-address (acl2::tp-address dst (s14-scratch-logical-counter-inputs p)))))
  (implies (and (s14-scratch-operating-domain p) (member-eq bank (s14-scratch-native-bank-names)))
    (and (acl2-numberp value)
         (equal (svex-eval (caddr (assoc-eq bank (nth pc (s14-scratch-original-pc-table)))) (s14-scratch-physical-counter-inputs p)) value))))
 :hints (("Goal" :use ((:instance s14-every-fitted-scratch-address-refines-m1
     (pc (nth 0 p)) (i (nth 1 p)) (j (nth 2 p)) (k (nth 3 p)) (ell (nth 4 p)) (pos (nth 5 p)) (token 0) (arg0 0))
     (:instance s14-scratch-bank-appears-at-every-legal-pc (bank (car (cadr (nth (nth 0 p) *s14-pc-insns*)))) (pc (nth 0 p))))
  :in-theory (union-theories '(s14-physical-scratch-addrs-match s14-scratch-operating-domain s14-scratch-logical-counter-inputs
       s14-scratch-physical-counter-inputs s14-scratch-original-pc-table s14-scratch-original-operand-is-number-valued
       s14-scratch-write-role-is-an-ordinary-destination (:e s14-scratch-native-bank-names) (:e member-equal)) (theory 'minimal-theory)) :do-not-induct t))))
(local (defthm s14-scratch-static-direction-index
 (and (equal (nth 1 xs) (cadr xs)) (equal (nth 2 xs) (caddr xs)))
 :hints (("Goal" :in-theory (enable nth)))))
(defthmd s14-all-m1-scratch-read-and-write-offsets-are-sampled-by-the-native-half-clock
 (let* ((env (s14-snapshot-state-env prior rst rx)) (p (s14-scratch-native-counter-values env))
        (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) (ins (nth (nth 0 p) *s14-pc-insns*))
        (bank (s14-read-bank arg)) (dst (cadr ins)) (locals (s14-scratch-logical-counter-inputs p)))
  (implies (and (svex-env-boolmasks-ok env (s14-scratch-native-types)) (s14-scratch-operating-domain p))
    (and (implies (and (member-eq bank (s14-scratch-native-bank-names)) (member-equal arg (cddr ins)))
                  (equal (s14-probe-word (s14-scratch-native-port-wires bank nil) pre)
                         (s14-flat-address (acl2::tp-address arg locals))))
         (implies (member-eq (car dst) (s14-scratch-native-bank-names))
                  (equal (s14-probe-word (s14-scratch-native-port-wires (car dst) t) pre)
                         (s14-flat-address (acl2::tp-address dst locals)))))))
 :hints (("Goal" :use ((:instance s14-scratch-reference-read-matches-at-projected-point
             (p (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))))
           (:instance s14-scratch-reference-write-matches-at-projected-point
             (p (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))))
           (:instance s14-scratch-fitted-port-for-a-number-valued-pc-row (wr nil) (bank (s14-read-bank arg)))
           (:instance s14-scratch-fitted-port-for-a-number-valued-pc-row (wr t) (bank (car (cadr (nth
             (nth 0 (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))) *s14-pc-insns*))))))
   :in-theory (union-theories '(s14-scratch-operating-domain (:e booleanp) s14-scratch-static-direction-index (:e zp) (:e binary-+) (:e equal))
                   (theory 'minimal-theory)) :do-not-induct t)))

; Expose the result at the bank-local offset consumed by the operand-history proof.
(defun s14-scratch-storage-lane-index (bank lanes)
 (if (or (endp lanes) (eq bank (caar lanes))) 0 (1+ (s14-scratch-storage-lane-index bank (cdr lanes)))))
(local (defthm s14-scratch-lane-index-associates-the-original-pin-row
 (implies (member-equal bank (strip-cars lanes))
  (and (equal (nth (s14-scratch-storage-lane-index bank lanes) lanes) (assoc-equal bank lanes))
       (< (s14-scratch-storage-lane-index bank lanes) (len lanes))))
 :hints (("Goal" :induct (len lanes) :in-theory (enable strip-cars member-equal nth s14-scratch-storage-lane-index)))))
(local (defthm s14-scratch-all-bank-indices-are-in-the-fitted-catalog
 (implies (member-eq bank (s14-scratch-native-bank-names)) (member-eq bank (strip-cars (s14-native-strobe-catalog))))
 :hints (("Goal" :in-theory (enable s14-scratch-native-bank-names s14-native-strobe-catalog)))))
(defthmd s14-prior-native-scratch-offset-is-the-routed-physical-port
 (let* ((env (s14-snapshot-state-env prior rst rx)) (lanes (s14-native-strobe-catalog)) (idx (s14-scratch-storage-lane-index bank lanes)))
  (implies (and (member-eq bank (s14-scratch-native-bank-names)) (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
   (equal (s14-snapshot-predicted-local-offset idx wr lanes (svex-eval (s14-snapshot-predicted-address-word) env))
          (s14-probe-word (s14-scratch-native-port-wires bank wr) (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))))
 :hints (("Goal" :use ((:instance s14-snapshot-all-47-raw-address-words-are-board-input-functions
      (n (s14-scratch-storage-lane-index bank (s14-native-strobe-catalog))) (write wr))
     (:instance s14-scratch-lane-index-associates-the-original-pin-row (lanes (s14-native-strobe-catalog))))
   :in-theory (union-theories '(s14-scratch-native-port-wires s14-scratch-all-bank-indices-are-in-the-fitted-catalog
         (:type-prescription s14-scratch-storage-lane-index) natp) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-all-m1-scratch-operand-history-offsets-from-original-prior-registers
 (let* ((env (s14-snapshot-state-env prior rst rx)) (p (s14-scratch-native-counter-values env))
        (lanes (s14-native-strobe-catalog)) (packed (svex-eval (s14-snapshot-predicted-address-word) env))
        (ins (nth (nth 0 p) *s14-pc-insns*)) (bank (s14-read-bank arg)) (dst (cadr ins)) (locals (s14-scratch-logical-counter-inputs p)))
  (implies (and (svex-env-boolmasks-ok env (s14-scratch-native-types)) (s14-scratch-operating-domain p)
                (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
    (and (implies (and (member-eq bank (s14-scratch-native-bank-names)) (member-equal arg (cddr ins)))
           (equal (s14-snapshot-predicted-local-offset (s14-scratch-storage-lane-index bank lanes) nil lanes packed)
                  (s14-flat-address (acl2::tp-address arg locals))))
         (implies (member-eq (car dst) (s14-scratch-native-bank-names))
           (equal (s14-snapshot-predicted-local-offset (s14-scratch-storage-lane-index (car dst) lanes) t lanes packed)
                  (s14-flat-address (acl2::tp-address dst locals)))))))
 :hints (("Goal" :use (s14-all-m1-scratch-read-and-write-offsets-are-sampled-by-the-native-half-clock
       (:instance s14-prior-native-scratch-offset-is-the-routed-physical-port (wr nil) (bank (s14-read-bank arg)))
       (:instance s14-prior-native-scratch-offset-is-the-routed-physical-port (wr t) (bank (car (cadr (nth
             (nth 0 (s14-scratch-native-counter-values (s14-snapshot-state-env prior rst rx))) *s14-pc-insns*))))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))
