; Connect the original trained embedding tensor to the selected weight on the fit03 instruction issue edge.
(in-package "SV")
(include-book "fitted-trained-all-layer-projection-and-residual-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-eb-token () (ts-launch-word 10 '("core" . "token_operand") nil))
(defun ts-eb-guard () (m5d-vg-all (list (ts-factor-cursor 1 1)
 (ts-head-clock-sized 9 (ts-eb-token)) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-eb-address () (svex-call 'concat (list 6 (ts-gain-row) (ts-eb-token))))
(defun ts-eb-probe (mode actual)
 (let* ((a (ts-eb-address)) (bank (svex-call 'partsel (list 14 4 a))))
  (ts-qd-selected (ts-eb-guard) (if actual (ts-wr-observe mode)
   (case mode (:address (s14-public-limit-term 14 a)) (:select bank) (otherwise (svex-call 'lsh (list bank 1))))))))
(ts-factor-compare (ts-eb-probe :address t) (ts-eb-probe :address nil) ts-eb-address-at-read)
(ts-factor-compare (ts-eb-probe :select t) (ts-eb-probe :select nil) ts-eb-select-at-read)
(ts-factor-compare (ts-eb-probe :enable t) (ts-eb-probe :enable nil) ts-eb-enable-at-read)

(local (defthmd ts-eb-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-eb-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-eb-numeric-slice
  (implies (and (natp start) (natp width) (integerp (svex-eval form env)))
           (equal (svex-eval (svex-call 'partsel (list start width form)) env)
                  (loghead width (logtail start (svex-eval form env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))

(local (defthmd ts-eb-numeric-lsh
 (implies (and (natp (svex-eval sh env)) (integerp (svex-eval val env)))
   (equal (svex-eval (svex-call 'lsh (list sh val)) env) (ash (svex-eval val env) (svex-eval sh env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply 4vec-lsh 4vec-shift-core)))))

(defun ts-eb-coordinates-p (env)
 (and (unsigned-byte-p 9 (svex-eval (ts-eb-token) env)) (unsigned-byte-p 6 (svex-eval (ts-gain-row) env))))
(local (defthmd ts-eb-live-guard
 (implies (and (ts-factor-clock-p 1 1 env) (ts-eb-coordinates-p env)) (equal (svex-eval (ts-eb-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-eb-coordinates-p ts-eb-guard ts-factor-cursor ts-factor-clock-p ts-eb-known-equality ts-eb-eval-bitand
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons (:e car) (:e cdr) (:e consp)
     (:e endp) (:e natp) (:e integerp) (:e equal) (:e 4vec-bitand)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-eb-index (env)
 (logapp 6 (svex-eval (ts-gain-row) env) (svex-eval (ts-eb-token) env)))
(local (defthmd ts-eb-address-value
 (implies (ts-eb-coordinates-p env) (equal (svex-eval (ts-eb-address) env) (ts-eb-index env)))
 :hints (("Goal" :in-theory (enable ts-eb-address ts-eb-index ts-eb-coordinates-p svex-eval svexlist-eval svex-apply 4vec-concat
    4vec 2vec 2vec-p 2vec->val)))))

(defun ts-eb-read-form (mode)
 (let ((bank (svex-call 'partsel (list 14 4 (ts-eb-address)))))
  (case mode (:address (s14-public-limit-term 14 (ts-eb-address))) (:select bank) (otherwise (svex-call 'lsh (list bank 1))))))
(local (defthmd ts-eb-the-read-forms-agree
 (implies (and (member-equal mode '(:select :address :enable)) (ts-factor-clock-p 1 1 env) (ts-eb-coordinates-p env))
    (equal (svex-eval (ts-wr-observe mode) env) (svex-eval (ts-eb-read-form mode) env)))
 :hints (("Goal" :use (ts-eb-live-guard ts-eb-address-at-read ts-eb-select-at-read ts-eb-enable-at-read
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-eb-guard)) (rhs (ts-wr-observe mode)))
   (:instance ts-probability-true-guard-selects-the-expression (en (ts-eb-guard)) (rhs (ts-eb-read-form mode))))
    :in-theory (union-theories '(ts-eb-probe ts-eb-read-form ts-qd-selected member-equal endp car-cons cdr-cons (:e car)
     (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-eb-bank-natural (natp (loghead 4 x))))
(local (defthmd ts-eb-one-hot-image
 (implies (ts-eb-coordinates-p env)
  (equal (svex-eval (ts-eb-read-form :enable) env) (ash 1 (loghead 4 (logtail 14 (ts-eb-index env))))))
 :hints (("Goal" :use (ts-eb-address-value (:instance ts-eb-numeric-lsh (sh (svex-call 'partsel (list 14 4 (ts-eb-address)))) (val 1))
      (:instance ts-eb-numeric-slice (start 14) (width 4) (form (ts-eb-address))))
    :in-theory (union-theories '(ts-eb-read-form ts-eb-address-value (:t ts-eb-index) ts-eb-numeric-slice ts-eb-numeric-lsh
      ts-row-eval-of-integer ts-eb-bank-natural acl2::loghead-type (:e integerp) (:e equal) (:e natp)) (theory 'minimal-theory))))))
(defthmd ts-eb-the-fitted-embedding-reads-the-address-and-bank-of-the-requested-token-and-column
 (let* ((index (ts-eb-index env)) (bank (ts-wb-bank index)))
 (implies (and (ts-factor-clock-p 1 1 env) (ts-eb-coordinates-p env))
   (and (equal (svex-eval (ts-head-weight-read-address) env) (loghead 14 index))
        (equal (svex-eval (ts-head-weight-selector t) env) bank)
        (equal (svex-eval (ts-head-weight-port-enables) env) (ash 1 bank)))))
 :hints (("Goal" :use (ts-eb-one-hot-image ts-eb-address-value (:instance ts-eb-the-read-forms-agree (mode :address))
    (:instance ts-eb-the-read-forms-agree (mode :enable)) (:instance ts-eb-the-read-forms-agree (mode :select)))
    :in-theory (union-theories '(ts-eb-address-value (:t ts-eb-index) ts-wb-bank ts-eb-read-form ts-wr-observe ts-eb-numeric-slice ts-eb-numeric-lsh ts-rng-width-on-an-integer
      ts-row-eval-of-integer acl2::loghead-type (:e integerp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-eb-all-enable-pins-are-their-packed-lanes
 (implies (member-equal bank *ts-wb-banks*)
   (equal (svex-eval (ts-head-weight-read-enable bank) env) (svex-eval (ts-wb-enable-lane bank) env)))
 :hints (("Goal" :use (ts-wb-enable-0-is-its-packed-lane ts-wb-enable-1-is-its-packed-lane ts-wb-enable-2-is-its-packed-lane ts-wb-enable-3-is-its-packed-lane ts-wb-enable-4-is-its-packed-lane ts-wb-enable-5-is-its-packed-lane ts-wb-enable-6-is-its-packed-lane ts-wb-enable-7-is-its-packed-lane ts-wb-enable-8-is-its-packed-lane ts-wb-enable-9-is-its-packed-lane ts-wb-enable-10-is-its-packed-lane ts-wb-enable-11-is-its-packed-lane ts-wb-enable-12-is-its-packed-lane ts-wb-enable-13-is-its-packed-lane ts-wb-enable-14-is-its-packed-lane ts-wb-enable-15-is-its-packed-lane)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-eb-numeric-part-select-form
 (implies (natp bank)
   (equal (svex-eval (svex-call 'partsel (list bank 1 x)) env)
          (4vec-part-select bank 1 (svex-eval x env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-eb-numeric-lane
 (implies (natp bank)
   (equal (svex-eval (ts-wb-enable-lane bank) env)
      (4vec-part-select bank 1 (svex-eval (ts-head-weight-port-enables) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-wb-enable-lane ts-eb-numeric-part-select-form) (theory 'minimal-theory))))))
(local (defthmd ts-eb-bank-mode
 (implies (member-equal bank *ts-wb-banks*)
   (and (natp bank) (equal (4vec-part-select bank 1 (ash 1 bank)) 1) (equal (4vec-part-select bank 1 0) 0)))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)
         (:e ash) (:e 4vec-part-select) (:e natp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-eb-four-bits-name-a-fitted-bank
 (and (member-equal (loghead 4 x) *ts-wb-banks*) (unsigned-byte-p 14 (loghead 14 x))) :rule-classes nil))
(local (defthmd ts-eb-selected-bank-is-in-range
 (and (member-equal (ts-wb-bank index) *ts-wb-banks*) (unsigned-byte-p 14 (loghead 14 index)))
 :hints (("Goal" :use ((:instance ts-eb-four-bits-name-a-fitted-bank (x (logtail 14 index)))
                       (:instance ts-eb-four-bits-name-a-fitted-bank (x index)))
   :in-theory (union-theories '(ts-wb-bank) (theory 'minimal-theory))))))
(local (defthmd ts-eb-bank-captures-the-embedding
 (let* ((index (ts-eb-index env)) (bank (ts-wb-bank index)))
 (implies (and (ts-eb-coordinates-p env) (ts-factor-clock-p 1 1 env))
    (and (equal (svex-eval (ts-head-weight-selector t) env) bank)
         (equal (svex-eval (ts-head-weight-read-enable bank) env) 1)
         (equal (svex-eval (ts-head-weight-bank-clock bank) env) (ts-wb-model-bits index)))))
 :hints (("Goal" :use (ts-eb-the-fitted-embedding-reads-the-address-and-bank-of-the-requested-token-and-column
        (:instance ts-eb-selected-bank-is-in-range (index (ts-eb-index env)))
        (:instance ts-eb-all-enable-pins-are-their-packed-lanes (bank (ts-wb-bank (ts-eb-index env))))
        (:instance ts-eb-bank-mode (bank (ts-wb-bank (ts-eb-index env))))
        (:instance ts-eb-numeric-lane (bank (ts-wb-bank (ts-eb-index env))))
        (:instance ts-wb-bank-clock-captures-authenticated-word-or-holds (bank (ts-wb-bank (ts-eb-index env)))))
    :in-theory (union-theories '(ts-wb-bank ts-wb-model-bits (:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-eb-model-bits-fit-the-number-of-planes
  (unsigned-byte-p (len images) (s14-prom-plane-lookup 1 addr images))
  :hints (("Goal" :induct (s14-prom-plane-lookup 1 addr images)
           :in-theory (e/d (s14-prom-plane-lookup bitops::unsigned-byte-p-of-logapp)
                           (logapp logtail (tau-system)))))))

(local (defthmd ts-eb-bank-has-ten-weight-planes
 (implies (member-equal bank *ts-wb-banks*) (equal (len (nth bank *s14-native-w10*)) 10))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e nth) (:e len) (:e cdr) (:e car) (:e consp) (:e equal))
                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-eb-model-bits-fit
 (unsigned-byte-p 10 (ts-wb-model-bits index))
 :hints (("Goal" :use (ts-eb-selected-bank-is-in-range
    (:instance ts-eb-bank-has-ten-weight-planes (bank (ts-wb-bank index)))
    (:instance ts-eb-model-bits-fit-the-number-of-planes (addr (loghead 14 index)) (images (nth (ts-wb-bank index) *s14-native-w10*))))
   :in-theory (union-theories '(ts-wb-model-bits) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-eb-a-legal-index-uses-only-four-bank-bits
 (implies (unsigned-byte-p 18 index) (equal (loghead 4 (logtail 14 index)) (logtail 14 index)))
 :rule-classes nil))
(local (defthmd ts-eb-indexed-bits-are-the-canonical-coefficient
 (implies (and (unsigned-byte-p 18 index) (< index 260032))
   (equal (logext 10 (ts-wb-model-bits index)) (nth index (s14-fixed-weight-words))))
 :hints (("Goal" :use (ts-eb-a-legal-index-uses-only-four-bank-bits (:instance s14-every-immutable-bank-word (wa index)))
   :in-theory (union-theories '(ts-wb-model-bits ts-wb-bank s14-weight-value unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-eb-one-fitted-edge-transports-selected-word-and-bank
 (let ((before (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior)))
  (implies (and (ts-qn-bits-p p) (member-equal bank *ts-wb-banks*))
    (and (equal (svex-eval (ts-head-weight-bank-word bank) after)
                (svex-eval (ts-head-weight-bank-clock bank) before))
         (equal (svex-eval (ts-head-weight-selector nil) after)
                (svex-eval (ts-head-weight-selector t) before)))))
 :hints (("Goal" :use ((:instance ts-wb-next-edge-observes-bank-and-selector-updates
               (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-head-clock-state-after-uses-the-two-pin-bits)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-eb-index-geometry
 (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 row))
  (and (equal (logapp 6 row token) (+ (* 64 token) row))
       (unsigned-byte-p 18 (logapp 6 row token)) (< (logapp 6 row token) 260032)))
 :rule-classes nil))
(defthmd ts-eb-the-embedding-rom-clock-delivers-the-signed-trained-word-at-issue
 (let* ((before (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior))
        (word (svex-eval (ts-head-arithmetic-field :weight) after))
        (token (svex-eval (ts-eb-token) before)) (row (svex-eval (ts-gain-row) before)))
 (implies (and (ts-qn-bits-p p) (ts-factor-clock-p 1 1 before) (ts-eb-coordinates-p before))
   (and (unsigned-byte-p 10 word)
        (equal (logext 10 word) (acl2::tp-read (list :rom :emb 0 token row) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use ((:instance ts-eb-bank-captures-the-embedding (env (ts-qn-env p prior)))
   (:instance ts-eb-selected-bank-is-in-range (index (ts-eb-index (ts-qn-env p prior))))
   (:instance ts-eb-model-bits-fit (index (ts-eb-index (ts-qn-env p prior))))
   (:instance ts-eb-one-fitted-edge-transports-selected-word-and-bank (bank (ts-wb-bank (ts-eb-index (ts-qn-env p prior)))))
   (:instance ts-wr-any-of-the-sixteen-selected-rom-banks-supplies-the-actual-multiplier-weight
      (bank (ts-wb-bank (ts-eb-index (ts-qn-env p prior)))) (env (ts-factor-rising-env p q prior)))
   (:instance ts-eb-index-geometry (token (svex-eval (ts-eb-token) (ts-qn-env p prior))) (row (svex-eval (ts-gain-row) (ts-qn-env p prior))))
   (:instance ts-eb-indexed-bits-are-the-canonical-coefficient (index (ts-eb-index (ts-qn-env p prior))))
   (:instance ts-head-logit-flat-token-weight-is-the-reference-tensor-read (normalized ram)
     (row (svex-eval (ts-eb-token) (ts-qn-env p prior))) (column (svex-eval (ts-gain-row) (ts-qn-env p prior)))))
   :in-theory (union-theories '(ts-eb-index ts-eb-coordinates-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
