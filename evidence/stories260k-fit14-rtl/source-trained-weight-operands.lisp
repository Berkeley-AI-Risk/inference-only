(in-package "SV")

(include-book "source-stored-product-slots" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-rom-data" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(defund s260-weight-key-p (addr)
 (b* (((list tag kind ell row col) addr) (shape (assoc-eq kind *s14-table-geometry*)))
    (and (equal addr (list :rom kind ell row col)) (eq tag :rom) shape
       (natp ell) (< ell (cadr shape)) (natp row) (< row (caddr shape)) (natp col) (< col (cadddr shape)))))
(defthmd s260-pack-and-unpack-one-weight-table
 (b* ((stride (* rows cols)) (inner (+ (* row cols) col)) (flat (+ (* ell stride) inner)))
    (implies (and (posp layers) (posp rows) (posp cols) (natp ell) (< ell layers)
        (natp row) (< row rows) (natp col) (< col cols))
       (and (natp flat) (< flat (* layers stride)) (equal (floor flat stride) ell)
           (equal (mod (floor flat cols) rows) row) (equal (mod flat cols) col))))
 :hints (("Goal" :use ((:instance acl2::s14-row-major-digits (acl2::j (+ (* row cols) col)) (acl2::r ell) (acl2::cols (* rows cols)))
        (:instance acl2::s14-row-major-digits (acl2::j row) (acl2::r ell) (acl2::cols rows))
        (:instance acl2::s14-row-major-digits (acl2::j col) (acl2::r (+ (* ell rows) row)) (acl2::cols cols)))
    :in-theory (disable floor mod) :nonlinearp t :do-not-induct t)))

(defthmd s260-the-flat-weight-index-decodes-to-the-same-logical-address
 (let* ((key (list :rom bank ell row col)) (a (s14-flat-address key)))
    (implies (s260-weight-key-p key)
      (and (natp a) (< a 260032) (equal (s260-address-from-pins :weights a) key))))
 :hints (("Goal" :cases ((eq bank :emb) (eq bank :an) (eq bank :wq) (eq bank :wk) (eq bank :wv) (eq bank :wo) (eq bank :fn) (eq bank :w1) (eq bank :w2) (eq bank :w3) (eq bank :final))
    :use ((:instance s260-pack-and-unpack-one-weight-table
            (layers (cadr (assoc-eq bank *s14-table-geometry*)))
            (rows (caddr (assoc-eq bank *s14-table-geometry*)))
            (cols (cadddr (assoc-eq bank *s14-table-geometry*)))))
    :in-theory (e/d (s260-weight-key-p s14-flat-address s14-rom-offset s260-address-from-pins s260-probe-weight-address)
                    (floor mod)) :nonlinearp t :do-not-induct t)))

(defthmd s260-the-weight-read-pin-is-the-first-special-bank-enable
 (equal (nth 41 (s260-port-values (s260-access-outputs) pre)) (s260-core-pin "weight_read" pre))
 :hints (("Goal" :in-theory (enable s260-port-values s260-pin s260-core-pin nth))))
(defthmd s260-the-weight-enable-is-the-same-in-both-samples
 (let ((a (mv-nth 1 (s260-instrumented-rise prior pins fixed))) (b (mv-nth 1 (s260-service-rise prior pins fixed))))
  (equal (s260-core-pin "weight_read" a) (s260-core-pin "weight_read" b)))
 :hints (("Goal" :use ((:instance s260-pin-in-both-machine-samples (path '("core" . "weight_read"))))
   :in-theory (union-theories '(s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthmd s260-weight-address-map-contains-the-measured-flat-pin
 (equal (cadr (assoc-equal :weights (s260-sampled-bank-addresses sample))) (s260-core-pin "weight_addr" sample))
 :hints (("Goal" :expand ((:free (a b xs) (s260-bind-addresses (cons a b) xs))
            (:free (a b) (s260-port-values (cons a b) sample))
            (:free (a b) (take 1 (cons a b))))
  :in-theory (union-theories '(s260-sampled-bank-addresses acons s260-pin s260-core-pin endp atom assoc-equal
             (:e s260-address-output-paths) (:e svar) (:e equal) (:e car) (:e cdr) (:e consp) (:e zp) (:e binary-+)
              car-cons cdr-cons) (theory 'minimal-theory)))))


(defthmd s260-nth-at-following-length (equal (nth (+ 1 (len xs)) (cons a bs)) (nth (len xs) bs)))
(defthmd s260-nth-at-second-following-length (equal (nth (+ 1 (+ 1 (len xs))) (cons a (cons b bs))) (nth (len xs) bs)))
(defthmd s260-the-special-bank-enables-follow-the-variable-length-ordinary-bank-list
 (equal (nth (len (s260-access-bank-names banks)) (s260-real-bank-flags banks
     (append (s14-expected-bank-flags banks args dst readp writep) tail))) (car tail))
 :hints (("Goal" :induct (s260-access-bank-names banks)
    :in-theory (union-theories '(s260-access-bank-names s14-expected-bank-flags s260-real-bank-flags endp atom append len
         s260-nth-at-following-length s260-nth-at-second-following-length (:e len) (:e car) (:e cdr) (:e equal)
         (:type-prescription len) (:e consp) car-cons cdr-cons) (theory 'minimal-theory)))
  ("Subgoal *1/2" :expand ((s260-real-bank-flags banks
       (append (s14-expected-bank-flags banks args dst readp writep) tail))
       (s14-expected-bank-flags banks args dst readp writep)
       (:free (a b d) (append (cons a b) d))))
  ("Subgoal *1/1" :in-theory (enable nth s260-access-bank-names s14-expected-bank-flags s260-real-bank-flags))))

(defthmd s260-the-forty-first-enable-selects-an-explicit-weight-or-indexed-embedding-read
 (equal (nth 41 (s260-instruction-bank-strobes ins age store))
        (s14-b (or (and (equal age 0) (s14-uses-bank (cddr ins) :weights)) (and (equal age 1) (eq (car ins) :embed)))))
 :hints (("Goal" :use ((:instance s260-the-special-bank-enables-follow-the-variable-length-ordinary-bank-list
         (banks *s14-model-banks*) (args (cddr ins)) (dst (caadr ins)) (readp (equal age 0)) (writep (equal store 1))
         (tail (list (s14-b (or (and (equal age 0) (s14-uses-bank (cddr ins) :weights)) (and (equal age 1) (eq (car ins) :embed))))
           (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :rotary))) (s14-b (and (equal age 0) (s14-uses-bank (cddr ins) :tape)))
           (s14-b (and (equal age 1) (eq (car ins) :lut)))))))
   :in-theory (union-theories '(s260-instruction-bank-strobes s14-b eq eql (:e s260-access-bank-names) (:e len) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-source-weight-enable-follows-the-running-site-and-age
 (b* ((q (s260-saved-cursor prior fixed)) (ins (s260-address-instruction (nth 2 q))) (age (nth 3 q))
      (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s14-progress-domain q) (s260-compute-edge-permitted-p pre))
    (equal (s260-core-pin "weight_read" snap)
       (s14-b (or (and (equal age 0) (s14-uses-bank (cddr ins) :weights)) (and (equal age 1) (eq (car ins) :embed)))))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-strobes-for-the-actual-program-counters
   (:instance s260-the-weight-enable-is-the-same-in-both-samples (pins (list 1 rx)))
   (:instance s260-the-weight-read-pin-is-the-first-special-bank-enable (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))
   (:instance s260-the-forty-first-enable-selects-an-explicit-weight-or-indexed-embedding-read
    (ins (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed)))) (age (nth 3 (s260-saved-cursor prior fixed)))
    (store (if (equal (nth 3 (s260-saved-cursor prior fixed)) (1- (acl2::tp-slot (car (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))))) 1 0))))
   :in-theory (union-theories '(s260-measured-strobes cons-equal car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-the-held-ten-bit-word-preserves-its-encoding
 (equal (4vec-zero-ext 10 (loghead 10 x)) (loghead 10 x))
 :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val))))
(defthmd s260-trained-weight-at-fetch-is-still-on-the-read-register-on-the-issue-clock
 (b* ((fixed (s260-source-configuration))
      ((mv wait fetch &) (s260-instrumented-rise prior (list 1 fetch-rx) fixed))
      ((mv at-issue held &) (s260-instrumented-rise wait (list 1 wait-rx) fixed))
      (sample (mv-nth 1 (s260-instrumented-rise at-issue (list 1 issue-rx) fixed))))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (bitp issue-rx) (natp addr) (< addr 260032)
       (equal (s260-core-pin "weight_read" fetch) 1) (equal (s260-core-pin "weight_addr" fetch) addr)
       (equal (s260-core-pin "weight_read" held) 0))
    (equal (s260-core-pin "weight_q" sample) (loghead 10 (nth addr (s260-trained-rom-words :weights))))))
 :hints (("Goal" :do-not '(preprocess) :use (
   (:instance s260-the-held-ten-bit-word-preserves-its-encoding (x (nth addr (s260-trained-rom-words :weights))))
   (:instance stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address (pins (list 1 fetch-rx)))
   (:instance stories260k-rtl-source-weight-port-returns-the-trained-word-at-every-legal-address (pins (list 1 wait-rx)) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))))
   (:instance s260-embed-register-fields (fixed (s260-source-configuration)) (rx fetch-rx))
   (:instance s260-embed-register-fields (fixed (s260-source-configuration)) (rx wait-rx) (prior (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration)))))
   (:instance s260-embed-register-fields (fixed (s260-source-configuration)) (rx issue-rx) (prior (mv-nth 0 (s260-instrumented-rise (mv-nth 0 (s260-instrumented-rise prior (list 1 fetch-rx) (s260-source-configuration))) (list 1 wait-rx) (s260-source-configuration))))))
   :in-theory (union-theories '(s260-bit-pins-are-four-state (:e bitp) (:e equal) (:e 4vec-p) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-operand-environment-reads-weight-q
 (equal (svex-env-lookup "weight_q" (s260-operand-pin-env snapshot)) (s260-core-pin "weight_q" snapshot))
 :hints (("Goal" :in-theory (enable s260-operand-pin-env s260-core-pin s260-pin
           s260-port-values s260-operand-paths s260-operand-sources svex-env-lookup))))
(defthmd s260-the-explicit-weight-operand-expression-reads-weight-q
 (implies (eq (s14-read-bank arg) :weights)
   (equal (svex-eval (s14-operand-expression arg) (s260-operand-pin-env snapshot))
          (s260-signed-bus 10 (s260-core-pin "weight_q" snapshot))))
 :hints (("Goal" :use ((:instance s260-signed-port-term-denotes-the-full-64-bit-argument (width 10) (name "weight_q") (env (s260-operand-pin-env snapshot))))
    :in-theory (e/d (s14-read-bank s14-operand-expression s260-operand-environment-reads-weight-q)
                   (svex-eval s260-operand-pin-env s260-signed-bus)) :do-not-induct t)))
(defthm s260-an-explicit-weight-argument-is-sign-extended-onto-its-own-bus
 (b* ((pins (list 1 rx)) (pre (mv-nth 1 (s260-service-rise prior pins fixed))) (pc (s260-core-pin "pc" pre))
      (args (cddr (s260-address-instruction pc))) (arg (nth index args)))
  (implies (and (bitp rx) (natp pc) (< pc 104) (natp index) (< index 4) (< index (len args)) (eq (s14-read-bank arg) :weights))
    (equal (nth index (s260-port-values (s260-operand-outputs) pre)) (s260-signed-bus 10 (s260-core-pin "weight_q" pre)))))
 :hints (("Goal" :use ((:instance stories260k-rtl-issue-arguments-select-each-reference-operand-in-order (pins (list 1 rx)))
   (:instance s260-one-position-in-the-decoded-argument-buses (n 4) (args (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))) (env (s260-operand-pin-env (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
   (:instance s260-the-explicit-weight-operand-expression-reads-weight-q (arg (nth index (cddr (s260-address-instruction (s260-core-pin "pc" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))))))) (snapshot (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed)))))
  :in-theory (union-theories '(s260-address-instruction s260-core-pin s260-pin s260-bit-pins-are-four-state (:e natp) (:e 4vec-p) car-cons cdr-cons)
     (theory 'minimal-theory)))) :rule-classes nil)

(defund s260-weight-argument-position-p (pc index)
 (and (natp index) (< index 4) (< index (len (cddr (s260-address-instruction pc))))
      (eq (s14-read-bank (s260-source-operand-template pc index)) :weights)))
(defthmd s260-selected-weight-position-implies-the-instruction-requests-weights
 (implies (and (natp index) (< index (len args)) (equal (s14-read-bank (nth index args)) :weights))
   (s14-uses-bank args :weights))
 :hints (("Goal" :induct (nth index args) :in-theory (e/d (nth s14-uses-bank) (s14-read-bank)))))
(defthmd s260-resolving-a-rom-operand-pairs-the-address-with-its-model-value
 (let* ((arg (nth index args)) (key (acl2::tp-address arg env)))
  (implies (and (natp index) (< index (len args)) (consp arg))
      (equal (nth index (acl2::tp-args args env ram rom tape))
             (list key (acl2::tp-read key ram rom tape)))))
 :hints (("Goal" :induct (nth index args)
          :in-theory (e/d (nth acl2::tp-args) (acl2::tp-address acl2::tp-read acl2::tp-index)))))
(defthmd s260-resolved-key-is-in-the-list-of-read-addresses
 (implies (and (natp index) (< index (len pairs)) (equal (car (nth index pairs)) key))
    (member-equal key (strip-cars pairs)))
 :hints (("Goal" :induct (nth index pairs) :in-theory (enable nth strip-cars))))
(defthmd s260-selected-weight-address-comes-from-resolving-its-source-position
 (b* ((pc (nth 2 (s260-saved-cursor prior fixed))) (q (s260-saved-cursor prior fixed))
      (arg (s260-source-operand-template pc index)) (idx (s260-reference-index-env (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q) (nth 8 q)))
      (tx (acl2::m5d-inflight rom s)) (key (acl2::tp-address arg idx)))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (s260-weight-argument-position-p pc index)
           (not (member-equal (car tx) '(:embed :lut))))
    (and (equal (nth index (cadr tx)) (list key (acl2::tp-read key (acl2::tp-get :ram s) rom (acl2::tp-get :tape s))))
         (eq (s14-read-bank key) :weights) (member-equal key (s260-direct-read-addresses tx))
         (s14-uses-bank (cddr (s260-address-instruction pc)) :weights))))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode (rx 0))
    (:instance s260-read-bank-survives-address-resolution (arg (s260-source-operand-template (nth 2 (s260-saved-cursor prior fixed)) index))
      (idx (s260-reference-index-env (nth 4 (s260-saved-cursor prior fixed)) (nth 5 (s260-saved-cursor prior fixed)) (nth 6 (s260-saved-cursor prior fixed)) (nth 7 (s260-saved-cursor prior fixed)) (nth 8 (s260-saved-cursor prior fixed)))))
    (:instance s260-selected-weight-position-implies-the-instruction-requests-weights (args (cddr (s260-address-instruction (nth 2 (s260-saved-cursor prior fixed))))))
    (:instance s260-resolved-key-is-in-the-list-of-read-addresses (pairs (cadr (acl2::m5d-inflight rom s))) (key (car (nth index (cadr (acl2::m5d-inflight rom s)))))))
 :in-theory (union-theories '(s260-weight-argument-position-p s260-source-operand-template s260-site-transaction-for-cursor
    s260-model-transaction-at-source-site acl2::tp-transaction s260-resolving-a-rom-operand-pairs-the-address-with-its-model-value
    s260-operand-list-keeps-length s260-direct-read-addresses
    (:e bitp) s14-read-bank (:e consp) (:e equal) member-equal eq eql car-cons cdr-cons)
 (theory 'minimal-theory)))))

(defthmd s260-the-weight-register-is-the-same-in-both-samples
 (equal (s260-core-pin "weight_q" (mv-nth 1 (s260-service-rise prior pins fixed)))
        (s260-core-pin "weight_q" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
 :hints (("Goal" :use ((:instance s260-pin-in-both-machine-samples (path '("core" . "weight_q"))))
   :in-theory (union-theories '(s260-core-pin (:e svar) (:e svex-lookup) (:e s260-machine) (:e car) (:e cdr)) (theory 'minimal-theory)))))
(defthm s260-weight-key-is-a-five-field-rom-address
 (implies (s260-weight-key-p key)
   (and (equal key (list :rom (cadr key) (caddr key) (cadddr key) (nth 4 key))) (equal (car key) :rom)))
 :hints (("Goal" :in-theory (enable s260-weight-key-p nth))) :rule-classes nil)
(defthmd s260-rom-address-ignores-the-ram-and-tape
 (implies (equal (car key) :rom)
      (equal (acl2::tp-read key nil rom nil) (acl2::tp-read key ram rom tape)))
 :hints (("Goal" :in-theory (enable acl2::tp-read))))
(defthmd s260-a-weight-key-has-the-checked-released-coefficient
 (implies (s260-weight-key-p key)
   (let* ((a (s14-flat-address key)) (v (nth a (s260-trained-rom-words :weights))))
       (and (natp a) (< a 260032) (signed-byte-p 10 v)
            (equal v (acl2::tp-read key ram (s260-trained-tensors) tape)))))
 :hints (("Goal" :do-not '(preprocess) :use
    (s260-weight-key-is-a-five-field-rom-address
     (:instance s260-rom-address-ignores-the-ram-and-tape (rom (s260-trained-tensors)))
     (:instance s260-the-flat-weight-index-decodes-to-the-same-logical-address
      (bank (cadr key)) (ell (caddr key)) (row (cadddr key)) (col (nth 4 key)))
     (:instance s260-all-rom-observer-addresses-select-the-model (bank :weights) (i (s14-flat-address key)))
     (:instance s260-weight-image-at-logical-address (a (s14-flat-address key))))
   :in-theory (union-theories '(s260-model-at-bus-address) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s260-the-running-weight-address-is-the-flat-index-of-the-reference-key
 (b* ((tx (acl2::m5d-inflight rom s)) (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (s260-core-matches-running-model prior fixed s rom) (bitp rx)
       (natp (s14-flat-address key)) (eq (s14-read-bank key) :weights) (member-equal key (s260-direct-read-addresses tx)))
    (equal (s260-core-pin "weight_addr" snap) (s14-flat-address key))))
 :hints (("Goal" :use ((:instance stories260k-rtl-every-direct-array-read-port-addresses-the-operand-of-the-running-reference-transaction (addr key))
    (:instance s260-weight-address-map-contains-the-measured-flat-pin (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
   :in-theory (union-theories '(s260-flat-read-port eq (:e assoc-equal) (:e equal) unicity-of-1 fix natp) (theory 'minimal-theory)))))
(defthmd s260-a-running-read-enables-weight-fetch-on-zero-and-holds-it-on-one
 (b* ((tx (acl2::m5d-inflight rom s)) (age (acl2::tp-get :age s)) (q (s260-saved-cursor prior fixed))
       (pre (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) (snap (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
  (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom) (s260-compute-edge-permitted-p pre)
         (not (eq (car tx) :embed))
         (implies (equal age 0) (s14-uses-bank (cddr (s260-address-instruction (nth 2 q))) :weights)))
      (equal (s260-core-pin "weight_read" snap) (if (equal age 0) 1 0))))
 :hints (("Goal" :do-not '(preprocess) :use (s260-source-weight-enable-follows-the-running-site-and-age
    s260-aligned-transaction-has-the-current-source-operation
    stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
   :in-theory (union-theories '(s260-core-matches-running-model s14-b eq (:e equal)) (theory 'minimal-theory)))))

(defthmd s260-a-reached-weight-read-selects-the-model-flat-address-and-holds-after-fetch
 (b* ((fixed (s260-source-configuration)) (rom (s260-trained-tensors)) ((mv wait fetch0 &) (s260-service-rise prior (list 1 fetch-rx) fixed))
      (wait0 (mv-nth 1 (s260-service-rise wait (list 1 wait-rx) fixed)))
      (fetch (mv-nth 1 (s260-instrumented-rise prior (list 1 fetch-rx) fixed)))
      (held (mv-nth 1 (s260-instrumented-rise wait (list 1 wait-rx) fixed)))
      (tx (acl2::m5d-inflight rom s)) (pc (nth 2 (s260-saved-cursor prior fixed)))
      (key (car (nth index (cadr tx)))) (a (s14-flat-address key)))
  (implies (and (bitp fetch-rx) (bitp wait-rx) (s260-core-matches-running-model prior fixed s rom)
         (equal (acl2::tp-get :age s) 0) (equal (s260-pin "clear" fetch0) 0) (equal (s260-pin "clear" wait0) 0)
         (not (s260-reference-cancel-p s)) (not (member-equal (car tx) '(:embed :lut)))
         (s260-weight-argument-position-p pc index) (natp a))
    (and (equal (s260-core-pin "weight_read" fetch) 1) (equal (s260-core-pin "weight_read" held) 0)
         (equal (s260-core-pin "weight_addr" fetch) a))))
 :hints (("Goal" :do-not '(preprocess) :use (
    (:instance s260-fetch-and-wait-exclude-faults-at-every-reached-instruction (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
    (:instance s260-synchronized-intake-clock (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx fetch-rx))
    (:instance s260-selected-weight-address-comes-from-resolving-its-source-position (fixed (s260-source-configuration)) (rom (s260-trained-tensors)))
    (:instance s260-a-running-read-enables-weight-fetch-on-zero-and-holds-it-on-one (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx fetch-rx))
    (:instance s260-a-running-read-enables-weight-fetch-on-zero-and-holds-it-on-one (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (prior (mv-nth 0 (s260-service-rise prior (list 1 fetch-rx) (s260-source-configuration)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 fetch-rx) edge (s260-trained-tensors) s))) (rx wait-rx))
    (:instance s260-the-running-weight-address-is-the-flat-index-of-the-reference-key (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (rx fetch-rx) (key (car (nth index (cadr (acl2::m5d-inflight (s260-trained-tensors) s)))))))
  :in-theory (union-theories '(member-equal (:e natp) (:e <) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))
