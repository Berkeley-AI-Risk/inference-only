; Connect the two fitted normalization ROM reads in each transformer layer to the exact trained attention and feed-forward gain coefficients.
(in-package "SV")
(include-book "fitted-gate-up-activation-lookup-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-layer-gain-role (pc) (if (equal pc 6) :an :fn))
(defun ts-layer-gain-bank (pc) (logtail 14 (s14-rom-offset (ts-layer-gain-role pc) *s14-table-geometry*)))
(defun ts-layer-gain-base (pc) (loghead 14 (s14-rom-offset (ts-layer-gain-role pc) *s14-table-geometry*)))
(defun ts-layer-gain-form (pc)
 (svex-call '+ (list (ts-layer-gain-base pc)
    (svex-call '+ (list (svex-call '* (list 64 (ts-launch-observe :layer))) (ts-gain-row))))))
(defun ts-layer-gain-guard (pc age)
 (m5d-vg-all (list (ts-factor-cursor pc age) (ts-head-clock-sized 3 (ts-launch-observe :layer)) (ts-head-clock-sized 6 (ts-gain-row)))))
(defun ts-layer-gain-port (pc age kind actual)
 (let ((bank (ts-layer-gain-bank pc)))
  (ts-qd-selected (ts-layer-gain-guard pc age)
   (case kind (:address (if actual (ts-head-weight-read-address) (ts-layer-gain-form pc)))
     (:enable (if actual (ts-head-weight-read-enable bank) (if (equal age 0) 1 0)))
     (otherwise (if actual (ts-head-weight-selector t) (if (equal age 0) bank (ts-head-weight-selector nil))))))))
(defmacro ts-layer-gain-check (pc age kind name)
 `(ts-factor-compare (ts-layer-gain-port ,pc ,age ,kind t) (ts-layer-gain-port ,pc ,age ,kind nil) ,name))
(ts-layer-gain-check 6 0 :address ts-layer-gain-6-0-address)
(ts-layer-gain-check 6 0 :enable ts-layer-gain-6-0-enable)
(ts-layer-gain-check 6 0 :selector ts-layer-gain-6-0-selector)
(ts-layer-gain-check 6 1 :enable ts-layer-gain-6-1-enable)
(ts-layer-gain-check 6 1 :selector ts-layer-gain-6-1-selector)
(ts-layer-gain-check 63 0 :address ts-layer-gain-63-0-address)
(ts-layer-gain-check 63 0 :enable ts-layer-gain-63-0-enable)
(ts-layer-gain-check 63 0 :selector ts-layer-gain-63-0-selector)
(ts-layer-gain-check 63 1 :enable ts-layer-gain-63-1-enable)
(ts-layer-gain-check 63 1 :selector ts-layer-gain-63-1-selector)
(assert-event (and (equal (ts-layer-gain-bank 6) 2) (equal (ts-layer-gain-base 6) 0) (equal (ts-layer-gain-bank 63) 5) (equal (ts-layer-gain-base 63) 12608)))


(local (defthmd ts-layer-gain-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-layer-gain-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-layer-gain-cursor-value
 (implies (and (natp pc) (natp age) (ts-factor-clock-p pc age env)) (equal (svex-eval (ts-factor-cursor pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-factor-cursor ts-factor-clock-p ts-layer-gain-equality m5d-vg-all ts-layer-gain-bitand
     ts-row-eval-of-integer natp (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-arithmetic
  (implies (and (integerp (svex-eval lhs env)) (integerp (svex-eval rhs env)))
           (and (equal (svex-eval (svex-call '+ (list lhs rhs)) env)
                       (+ (svex-eval lhs env) (svex-eval rhs env)))
                (equal (svex-eval (svex-call '* (list lhs rhs)) env)
                       (* (svex-eval lhs env) (svex-eval rhs env)))))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply
                                     4vec-plus 4vec-times 4vec-p-when-integerp)))))
(defun ts-layer-gain-coordinate-p (pc age ell row env)
 (and (member-equal pc '(6 63)) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row)
      (ts-factor-clock-p pc age env) (equal (svex-eval (ts-launch-observe :layer) env) ell)
      (equal (svex-eval (ts-gain-row) env) row)))
(local (defthmd ts-layer-gain-active
 (implies (and (ts-layer-gain-coordinate-p pc age ell row env) (natp age))
    (equal (svex-eval (ts-layer-gain-guard pc age) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-guard ts-layer-gain-cursor-value
     ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-layer-gain-bitand ts-row-eval-of-integer
     member-equal endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-at-0-address
 (implies (ts-layer-gain-coordinate-p pc 0 ell row env)
  (equal (svex-eval (ts-head-weight-read-address) env) (svex-eval (ts-layer-gain-form pc) env)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-active (age 0))
       ts-layer-gain-6-0-address ts-layer-gain-63-0-address
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs (ts-head-weight-read-address)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs (ts-layer-gain-form pc))))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-port ts-qd-selected member-equal car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-at-0-enable
 (implies (ts-layer-gain-coordinate-p pc 0 ell row env)
  (equal (svex-eval (ts-head-weight-read-enable (ts-layer-gain-bank pc)) env) (svex-eval 1 env)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-active (age 0))
       ts-layer-gain-6-0-enable ts-layer-gain-63-0-enable
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs (ts-head-weight-read-enable (ts-layer-gain-bank pc))))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs 1)))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-port ts-qd-selected member-equal car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-at-0-selector
 (implies (ts-layer-gain-coordinate-p pc 0 ell row env)
  (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-layer-gain-bank pc) env)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-active (age 0))
       ts-layer-gain-6-0-selector ts-layer-gain-63-0-selector
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs (ts-head-weight-selector t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 0)) (rhs (ts-layer-gain-bank pc))))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-port ts-qd-selected member-equal car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-at-1-enable
 (implies (ts-layer-gain-coordinate-p pc 1 ell row env)
  (equal (svex-eval (ts-head-weight-read-enable (ts-layer-gain-bank pc)) env) (svex-eval 0 env)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-active (age 1))
       ts-layer-gain-6-1-enable ts-layer-gain-63-1-enable
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 1)) (rhs (ts-head-weight-read-enable (ts-layer-gain-bank pc))))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 1)) (rhs 0)))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-port ts-qd-selected member-equal car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-at-1-selector
 (implies (ts-layer-gain-coordinate-p pc 1 ell row env)
  (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-active (age 1))
       ts-layer-gain-6-1-selector ts-layer-gain-63-1-selector
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 1)) (rhs (ts-head-weight-selector t)))
       (:instance ts-probability-true-guard-selects-the-expression (en (ts-layer-gain-guard pc 1)) (rhs (ts-head-weight-selector nil))))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-port ts-qd-selected member-equal car-cons cdr-cons
        (:e car) (:e cdr) (:e consp) (:e natp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defun ts-layer-gain-address (pc ell row) (list :rom (ts-layer-gain-role pc) ell 0 row))
(defun ts-layer-gain-local (pc ell row) (+ (ts-layer-gain-base pc) (* 64 ell) row))
(defun ts-layer-gain-bits (pc ell row)
 (s14-prom-plane-lookup 1 (ts-layer-gain-local pc ell row) (nth (ts-layer-gain-bank pc) *s14-native-w10*)))
(local (defthmd ts-layer-gain-plane-width
  (unsigned-byte-p (len images) (s14-prom-plane-lookup 1 addr images))
  :hints (("Goal" :induct (s14-prom-plane-lookup 1 addr images)
           :in-theory (e/d (s14-prom-plane-lookup bitops::unsigned-byte-p-of-logapp)
                           (logapp logtail (tau-system)))))))
(local (defthmd ts-layer-gain-width
 (implies (member-equal pc '(6 63)) (unsigned-byte-p 10 (ts-layer-gain-bits pc ell row)))
 :hints (("Goal" :cases ((equal pc 6)) :use ((:instance ts-layer-gain-plane-width (addr (ts-layer-gain-local pc ell row))
     (images (nth (ts-layer-gain-bank pc) *s14-native-w10*))))
  :in-theory (union-theories '(ts-layer-gain-bits member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e ts-layer-gain-bank)
   (:e len) (:e nth) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-index
 (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row) (< ell 5))
  (and (acl2::s14-model-index-p (ts-layer-gain-address pc ell row) acl2::*s14-learned-dimensions*)
       (equal (s14-flat-address (ts-layer-gain-address pc ell row))
        (+ (if (equal pc 6) 32768 94528) (* 64 ell) row))))
 :hints (("Goal" :cases ((equal pc 6))
  :in-theory (enable ts-layer-gain-address ts-layer-gain-role s14-flat-address acl2::s14-model-index-p
      unsigned-byte-p integer-range-p member-equal natp)))))
(local (fgl::def-fgl-thm ts-layer-gain-field-split
 (let* ((ell (loghead 3 ell)) (row (loghead 6 row)) (base (if attention 32768 94528)) (value (+ base (* 64 ell) row)))
  (and (equal (logtail 14 value) (if attention 2 5))
       (unsigned-byte-p 14 (+ (if attention 0 12608) (* 64 ell) row))
       (equal (loghead 14 value) (+ (if attention 0 12608) (* 64 ell) row)))) :rule-classes nil))
(local (defthmd ts-layer-gain-offsets
 (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row) (< ell 5))
  (let ((index (s14-flat-address (ts-layer-gain-address pc ell row))))
   (and (equal (logtail 14 index) (ts-layer-gain-bank pc))
       (unsigned-byte-p 14 (ts-layer-gain-local pc ell row))
       (equal (loghead 14 index) (ts-layer-gain-local pc ell row)))))
 :hints (("Goal" :use (ts-layer-gain-index (:instance ts-layer-gain-field-split (attention (equal pc 6))))
    :cases ((equal pc 6)) :in-theory (union-theories '(ts-layer-gain-local acl2::loghead-identity member-equal
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e ts-layer-gain-bank) (:e ts-layer-gain-base) (:e member-equal) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-same-weights (equal (s14-fixed-weight-words) (acl2::s14-flat-canonical-weights))))
(defthmd ts-layer-gain-the-physical-normalization-banks-contain-the-640-trained-layer-coefficients
 (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row) (< ell 5))
   (and (unsigned-byte-p 10 (ts-layer-gain-bits pc ell row))
        (equal (logext 10 (ts-layer-gain-bits pc ell row))
           (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use (ts-layer-gain-offsets ts-layer-gain-index ts-layer-gain-width
        (:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr (ts-layer-gain-address pc ell row)))
        (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
              (acl2::addr (ts-layer-gain-address pc ell row)) (acl2::ram ram) (acl2::tape tape))
        (:instance s14-every-immutable-bank-word (wa (s14-flat-address (ts-layer-gain-address pc ell row)))))
    :in-theory (union-theories '(ts-layer-gain-bits ts-layer-gain-same-weights s14-weight-value natp
         unsigned-byte-p integer-range-p (:e expt) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-layer-gain-read-address-and-enable
 (implies (ts-layer-gain-coordinate-p pc 0 ell row env)
  (and (equal (svex-eval (ts-head-weight-read-address) env) (ts-layer-gain-local pc ell row))
       (equal (svex-eval (ts-head-weight-read-enable (ts-layer-gain-bank pc)) env) 1)
       (equal (svex-eval (ts-head-weight-selector t) env) (ts-layer-gain-bank pc))))
 :hints (("Goal" :use (ts-layer-gain-at-0-address ts-layer-gain-at-0-enable ts-layer-gain-at-0-selector) :cases ((equal pc 6))
    :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-form ts-layer-gain-local ts-layer-gain-arithmetic
       ts-row-eval-of-integer member-equal acl2::unsigned-byte-p-forward car-cons cdr-cons
       (:e car) (:e cdr) (:e consp) (:e ts-layer-gain-bank) (:e ts-layer-gain-base) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-read-word
 (implies (and (ts-layer-gain-coordinate-p pc 0 ell row env) (< ell 5))
   (and (equal (svex-eval (ts-head-weight-bank-clock (ts-layer-gain-bank pc)) env) (ts-layer-gain-bits pc ell row))
        (equal (svex-eval (ts-head-weight-selector t) env) (ts-layer-gain-bank pc))))
 :hints (("Goal" :use (ts-layer-gain-read-address-and-enable ts-layer-gain-offsets
      (:instance ts-wb-bank-clock-captures-authenticated-word-or-holds (bank (ts-layer-gain-bank pc)))) :cases ((equal pc 6))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-layer-gain-bits member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
       (:e ts-layer-gain-bank) (:e bitp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-hold-word
 (implies (ts-layer-gain-coordinate-p pc 1 ell row env)
   (and (equal (svex-eval (ts-head-weight-bank-clock (ts-layer-gain-bank pc)) env)
               (svex-eval (ts-head-weight-bank-word (ts-layer-gain-bank pc)) env))
        (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env))))
 :hints (("Goal" :use (ts-layer-gain-at-1-enable ts-layer-gain-at-1-selector
      (:instance ts-wb-bank-clock-captures-authenticated-word-or-holds (bank (ts-layer-gain-bank pc)))) :cases ((equal pc 6))
   :in-theory (union-theories '(ts-layer-gain-coordinate-p ts-row-eval-of-integer member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp)
       (:e ts-layer-gain-bank) (:e integerp) (:e bitp) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-layer-gain-edge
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

(defun ts-layer-gain-fetch-p (pc ell row read hold prior)
 (and (ts-qn-bits-p read) (ts-qn-bits-p hold) (< ell 5)
     (ts-layer-gain-coordinate-p pc 0 ell row (ts-qn-env read prior))
     (ts-layer-gain-coordinate-p pc 1 ell row (ts-factor-rising-env read hold prior))))
(defthmd ts-layer-gain-two-fitted-clocks-deliver-the-trained-attention-or-feed-forward-normalization-coefficient
 (let ((weight (svex-eval (ts-head-arithmetic-field :weight) (ts-factor-rising-env hold q (ts-row-state-after prior read)))))
 (implies (ts-layer-gain-fetch-p pc ell row read hold prior)
    (and (unsigned-byte-p 10 weight)
         (equal (logext 10 weight) (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (
      (:instance ts-layer-gain-read-word (env (ts-qn-env read prior)))
      (:instance ts-layer-gain-hold-word (env (ts-factor-rising-env read hold prior)))
      (:instance ts-layer-gain-edge (bank (ts-layer-gain-bank pc)) (p read) (q hold))
      (:instance ts-layer-gain-edge (bank (ts-layer-gain-bank pc)) (p hold) (prior (ts-row-state-after prior read)))
      (:instance ts-wr-any-of-the-sixteen-selected-rom-banks-supplies-the-actual-multiplier-weight (bank (ts-layer-gain-bank pc))
           (env (ts-factor-rising-env hold q (ts-row-state-after prior read))))
      ts-layer-gain-the-physical-normalization-banks-contain-the-640-trained-layer-coefficients)
   :cases ((equal pc 6))
   :in-theory (union-theories '(ts-factor-rising-env ts-layer-gain-fetch-p ts-layer-gain-coordinate-p member-equal car-cons cdr-cons
      (:e ts-layer-gain-bank) (:e member-equal) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
