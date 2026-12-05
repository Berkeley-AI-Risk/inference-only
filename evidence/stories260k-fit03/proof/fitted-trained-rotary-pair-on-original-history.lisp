; Derive both rotated cells from the original input pair and trained coefficients through every one of the 304 physical clocks.
(in-package "SV")
(include-book "fitted-trained-rotary-memory-and-scalar-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

(local (defthmd ts-rflat-offset-natural
 (implies (ts-rwalk-legal pc 0 row ell pos limit) (natp (ts-ri-offset pc row)))
 :hints (("Goal" :use ((:instance ts-ri-all-instruction-boundaries-are-the-original-rotary-time-slices (i 0)))
   :in-theory (union-theories '(ts-ri-layout (:t ts-ri-length) natp (:e natp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rflat-start
 (implies (natp k) (and (equal (ts-mp-env-at 0 (nthcdr k pins) (ts-mp-state-at k pins prior)) (ts-mp-env-at k pins prior))
      (equal (ts-qn-env (nth 0 (nthcdr k pins)) (ts-mp-state-at k pins prior)) (ts-mp-env-at k pins prior))))
 :hints (("Goal" :use ((:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (j 0)))
   :in-theory (e/d (ts-mp-env-at acl2::nth-of-nthcdr natp) (ts-mp-state-at nth nthcdr ts-qn-env))))))
(defthmd ts-rflat-the-rotation-history-contains-the-original-product-write
 (let* ((k (ts-ri-offset pc row)) (op (ts-ri-acc-op pc)) (a (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at k pins prior)))
     (state (ts-mp-state-at k pins prior)) (value (ts-ri-accumulate op a (ts-ri-product pc row pos state ram tape))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit)
           (member-equal pc *ts-rtr-sites*) (unsigned-byte-p 40 (ts-fr-word (ts-rq-bank pc) (ts-rq-index pc row) state))
           (or (eq op :mul) (unsigned-byte-p 64 a)))
     (equal (svex-eval (ts-norm-a (ts-rc-dest op) nil) (ts-mp-env-at (+ k 8) pins prior)) value)))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
      (:instance ts-ri-a-single-instruction-entry-determines-the-original-rotary-multiply-add-or-subtract (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior))))
   :in-theory (union-theories '(ts-rflat-start ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rflat-the-rotation-history-contains-the-rounded-scalar-write
 (let* ((k (ts-ri-offset pc row)) (raw (svex-eval (ts-rd-dest pc nil) (ts-mp-env-at k pins prior)))
        (v (svex-eval (ts-rd-dest pc nil) (ts-mp-env-at (+ k 128) pins prior))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal pc *ts-rd-sites*) (unsigned-byte-p 64 raw))
    (and (equal v (s14-div-result-word raw 16384)) (unsigned-byte-p 64 v))))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
    (:instance ts-rdiv-one-rotary-instruction-entry-writes-the-rounded-original-scalar-after-128-clocks (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior))
          (future (nth (+ (ts-ri-offset pc row) 128) pins))))
   :in-theory (union-theories '(ts-rflat-start ts-mp-env-at acl2::nth-of-nthcdr ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        acl2::commutativity-of-+ acl2::unicity-of-0 nfix fix natp (:e natp) (:e zp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rflat-the-rotation-history-contains-the-saturated-cell-write
 (let* ((k (ts-ri-offset pc row)) (v (svex-eval (ts-rs-scalar pc nil nil) (ts-mp-env-at k pins prior))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal pc *ts-rs-sites*)
     (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 v))
   (equal (ts-fr-word bank probe (ts-mp-state-at (+ k 8) pins prior))
        (if (and (eq bank (ts-rs-bank pc)) (equal probe (ts-rs-cell-index pc row)))
              (ts-rs-reference pc v) (ts-fr-word bank probe (ts-mp-state-at k pins prior))))))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
      (:instance ts-ri-a-single-saturation-entry-updates-only-the-selected-rotary-cell (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior))))
   :in-theory (union-theories '(ts-rs-input ts-rflat-start ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-rflat-duration (natp (ts-ri-length pc)) :hints (("Goal" :in-theory (enable ts-ri-length)))))
(defthmd ts-rflat-the-rotation-history-retains-each-unwritten-projection
 (let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (ts-rkeep-cell-p pc row bank probe)) (equal (ts-fr-word bank probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-fr-word bank probe (ts-mp-state-at k pins prior)))))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rflat-duration ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
    (:instance ts-rkeep-each-rotary-instruction-preserves-the-unwritten-projection-cell (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior)) (n (ts-ri-length pc))))
   :in-theory (union-theories '(ts-rflat-start ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rflat-the-rotation-history-retains-each-unwritten-activation
 (let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (unsigned-byte-p 6 probe)) (and (equal (ts-x-word probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-x-word probe (ts-mp-state-at k pins prior))) (equal (ts-head-activation-column-word probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-head-activation-column-word probe (ts-mp-state-at k pins prior))))))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rflat-duration ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
    (:instance ts-rkeep-each-rotary-instruction-preserves-the-unwritten-activations (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior)) (n (ts-ri-length pc))))
   :in-theory (union-theories '(ts-rflat-start ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-rflat-the-rotation-history-retains-each-unwritten-scalar
 (let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (booleanp b) (member-equal pc (ts-rr-scalar-sites b)) (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at k pins prior)))) (equal (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at (+ k (ts-ri-length pc)) pins prior)) (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at k pins prior)))))
 :hints (("Goal" :use (ts-rflat-offset-natural ts-rflat-duration ts-rkeep-the-original-rotation-history-supplies-every-instruction-entry
    (:instance ts-rkeep-each-rotary-instruction-preserves-the-unwritten-b-or-c-scalar (pins (nthcdr (ts-ri-offset pc row) pins)) (prior (ts-mp-state-at (ts-ri-offset pc row) pins prior)) (n (ts-ri-length pc))))
   :in-theory (union-theories '(ts-rflat-start ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state ts-ft-shifting-the-input-to-any-clock-preserves-its-observations (:e natp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rpair-domain (bank row)
 (and (member-eq bank '(:q :k)) (unsigned-byte-p (if (eq bank :q) 5 4) row)))
(defun ts-rpair-base (bank row) (+ (if (eq bank :q) 0 9728) (* 304 row)))
(defun ts-rpair-coefficient (sine pos row ram tape)
 (acl2::tp-read (list :rom (if sine :sin :cos) 0 pos (loghead 2 row)) ram (acl2::stories260k-fixed-rom) tape))
(defun ts-rpair-product (word coeff) (loghead 64 (* (logext 40 word) coeff)))
(defun ts-rpair-word (bank row delta observed probe pins prior)
 (ts-fr-word observed probe (ts-mp-state-at (+ (ts-rpair-base bank row) delta) pins prior)))
(defun ts-rpair-register (bank row delta name pins prior)
 (svex-eval (ts-norm-a name nil) (ts-mp-env-at (+ (ts-rpair-base bank row) delta) pins prior)))
(defun ts-rpair-input (bank row delta parity pins prior)
 (ts-rpair-word bank row delta bank (logapp 1 parity row) pins prior))
(defun ts-rpair-site (bank step) (+ (if (eq bank :q) 22 30) step))
(defun ts-rpair-start (step)
 (case step (0 0) (1 8) (2 16) (3 24) (4 32) (5 160) (6 288) (otherwise 296)))
(defun ts-rpair-duration (step) (if (member-equal step '(4 5)) 128 8))
(local (defthmd ts-rpair-site-layout
 (let ((pc (ts-rpair-site bank step)))
 (implies (and (ts-rpair-domain bank row) (ts-rwalk-domain ell pos limit) (member-equal step '(0 1 2 3 4 5 6 7)))
   (and (ts-rwalk-legal pc 0 row ell pos limit)
      (equal (ts-ri-offset pc row) (+ (ts-rpair-base bank row) (ts-rpair-start step)))
      (equal (ts-ri-length pc) (ts-rpair-duration step)))))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-site ts-rpair-domain ts-rpair-base ts-rpair-start ts-rpair-duration
    ts-rwalk-legal ts-ri-offset ts-ri-length ts-rwalk-slow member-equal car-cons cdr-cons acl2::associativity-of-+
    acl2::commutativity-of-+ acl2::commutativity-2-of-+ (:e <) (:e equal) (:e unsigned-byte-p) (:e member-equal)
    (:e binary-+) (:e car) (:e cdr) (:e consp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rpair-clock-add
 (implies (and (integerp i) (integerp j) (integerp k)) (equal (+ (+ k i) j) (+ k (+ i j))))
 :hints (("Goal" :in-theory (enable acl2::associativity-of-+)))))
(local (defthmd ts-rpair-index-bounds
 (implies (and (ts-rpair-domain bank row) (bitp parity)) (unsigned-byte-p 9 (logapp 1 parity row)))
 :hints (("Goal" :in-theory (enable ts-rpair-domain unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p)))))

(defun ts-rpair-live-p (bank row ell pos limit pins prior)
 (and (ts-rpair-domain bank row) (ts-rkeep-rotation-p ell pos limit pins prior)))
(local (defthmd ts-rpair-live-domain
 (implies (ts-rpair-live-p bank row ell pos limit pins prior)
   (and (ts-rpair-domain bank row) (member-eq bank '(:q :k)) (ts-rwalk-domain ell pos limit)
     (ts-rkeep-rotation-p ell pos limit pins prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-live-p ts-rpair-domain ts-rkeep-rotation-p) (theory 'minimal-theory))))))
(local (defthmd ts-rpair-base-integer (implies (ts-rpair-domain bank row) (integerp (ts-rpair-base bank row)))
 :hints (("Goal" :in-theory (enable ts-rpair-domain unsigned-byte-p integer-range-p ts-rpair-base)))))
(local (defthmd ts-rpair-add-constants
   (equal (+ (+ a b) c) (+ a (+ b c)))
   :hints (("Goal" :in-theory (enable acl2::associativity-of-+)))))
; Each multiplication reads the pair cell selected by this instruction.
; The coefficient comes from the trained model's sine or cosine table.
(defmacro ts-rpair-arithmetic-site (step first-clock last-clock op name parity sine rule-name)
 `(local (defthmd ,rule-name
   (let* ((a (ts-rpair-register bank row ,first-clock "a_q" pins prior))
          (x (ts-rpair-input bank row ,first-clock ,parity pins prior))
          (c (ts-rpair-coefficient ,sine pos row ram tape)))
   (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 40 x)
                 ,(if (eq op :mul) t '(unsigned-byte-p 64 a)))
     (equal (ts-rpair-register bank row ,last-clock ,name pins prior)
            (ts-ri-accumulate ,op a (ts-rpair-product x c)))))
   :hints (("Goal" :use (ts-rpair-live-domain ts-rpair-base-integer
       (:instance ts-rpair-site-layout (step ,step))
       (:instance ts-rflat-the-rotation-history-contains-the-original-product-write (pc (ts-rpair-site bank ,step))))
    :cases ((eq bank :q))
    :in-theory (union-theories '(ts-rpair-site ts-rpair-start ts-rpair-duration ts-rpair-input ts-rpair-word ts-rpair-register ts-rpair-product
           ts-rpair-coefficient ts-ri-acc-op ts-rc-dest ts-ri-product ts-rq-bank ts-rq-index ts-rq-parity ts-rtr-model-address ts-rtr-sine-p
           ts-rpair-add-constants member-equal car-cons cdr-cons (:e member-equal) (:e consp) (:e car) (:e cdr) (:e equal) (:e binary-+))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))))
(ts-rpair-arithmetic-site 0 0 8 :mul "a_q" 0 nil ts-rpair-first-product)
(ts-rpair-arithmetic-site 1 8 16 :sub "b_q" 1 t ts-rpair-subtract-product)
(ts-rpair-arithmetic-site 2 16 24 :mul "a_q" 0 t ts-rpair-second-product)
(ts-rpair-arithmetic-site 3 24 32 :add "c_q" 1 nil ts-rpair-add-product)

; These instructions leave every projection cell unchanged before the saturation writes.
(local (defthmd ts-rpair-readonly-step
 (let ((pc (ts-rpair-site bank step)))
 (implies (and (ts-rpair-domain bank row) (member-equal step '(0 1 2 3 4 5)) (member-equal observed *ts-qa-banks*))
     (ts-rkeep-cell-p pc row observed probe)))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-domain ts-rpair-site ts-rkeep-cell-p ts-qa-writers member-equal car-cons cdr-cons
    (:e member-equal) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rpair-keeps-projection-before-stores
 (let ((i (ts-rpair-start step)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (member-equal step '(0 1 2 3 4 5))
       (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
     (equal (ts-rpair-word bank row (+ i (ts-rpair-duration step)) observed probe pins prior)
            (ts-rpair-word bank row i observed probe pins prior))))
 :hints (("Goal" :use (ts-rpair-live-domain ts-rpair-readonly-step ts-rpair-site-layout
       (:instance ts-rflat-the-rotation-history-retains-each-unwritten-projection (bank observed) (pc (ts-rpair-site bank step))))
   :in-theory (union-theories '(ts-rpair-word ts-rpair-add-constants member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rpair-all-inputs-before-stores
 (let ((v (ts-rpair-word bank row 0 observed probe pins prior)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (and (equal (ts-rpair-word bank row 8 observed probe pins prior) v)
    (equal (ts-rpair-word bank row 16 observed probe pins prior) v)
    (equal (ts-rpair-word bank row 24 observed probe pins prior) v)
    (equal (ts-rpair-word bank row 32 observed probe pins prior) v)
    (equal (ts-rpair-word bank row 160 observed probe pins prior) v)
    (equal (ts-rpair-word bank row 288 observed probe pins prior) v))))
 :hints (("Goal" :use ((:instance ts-rpair-keeps-projection-before-stores (step 0))
      (:instance ts-rpair-keeps-projection-before-stores (step 1))
      (:instance ts-rpair-keeps-projection-before-stores (step 2))
      (:instance ts-rpair-keeps-projection-before-stores (step 3))
      (:instance ts-rpair-keeps-projection-before-stores (step 4))
      (:instance ts-rpair-keeps-projection-before-stores (step 5)))
  :in-theory (union-theories '((:e ts-rpair-start) (:e ts-rpair-duration) (:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-rpair-original-inputs
 (let ((v (ts-rpair-input bank row 0 parity pins prior)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (bitp parity))
   (and (equal (ts-rpair-input bank row 8 parity pins prior) v)
    (equal (ts-rpair-input bank row 16 parity pins prior) v)
    (equal (ts-rpair-input bank row 24 parity pins prior) v))))
 :hints (("Goal" :use (ts-rpair-live-domain ts-rpair-index-bounds
       (:instance ts-rpair-all-inputs-before-stores (observed bank) (probe (logapp 1 parity row))))
  :in-theory (union-theories '(ts-rpair-input member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
; B holds the difference and C holds the sum while the other scalar is being computed.
(defmacro ts-rpair-keep-scalar (step first-clock last-clock b name rule-name)
 `(local (defthmd ,rule-name
  (let ((v (ts-rpair-register bank row ,first-clock ,name pins prior)))
  (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 64 v))
     (equal (ts-rpair-register bank row ,last-clock ,name pins prior) v)))
  :hints (("Goal" :use (ts-rpair-live-domain (:instance ts-rpair-site-layout (step ,step))
        (:instance ts-rflat-the-rotation-history-retains-each-unwritten-scalar (pc (ts-rpair-site bank ,step)) (b ,b)))
    :cases ((eq bank :q))
    :in-theory (union-theories '(ts-rpair-site ts-rpair-start ts-rpair-duration ts-rpair-register ts-rr-scalar ts-rr-scalar-sites ts-rpair-add-constants
          member-equal car-cons cdr-cons (:e booleanp) (:e member-equal) (:e binary-+) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))))
(ts-rpair-keep-scalar 2 16 24 t "b_q" ts-rpair-keep-b-24)
(ts-rpair-keep-scalar 3 24 32 t "b_q" ts-rpair-keep-b-32)
(ts-rpair-keep-scalar 5 160 288 t "b_q" ts-rpair-keep-b-288)
(ts-rpair-keep-scalar 4 32 160 nil "c_q" ts-rpair-keep-c-160)
(ts-rpair-keep-scalar 6 288 296 nil "c_q" ts-rpair-keep-c-296)
(defmacro ts-rpair-divide (step first-clock last-clock name rule-name)
 `(local (defthmd ,rule-name
  (let ((x (ts-rpair-register bank row ,first-clock ,name pins prior))
        (v (ts-rpair-register bank row ,last-clock ,name pins prior)))
  (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 64 x))
     (and (equal v (s14-div-result-word x 16384)) (unsigned-byte-p 64 v))))
  :hints (("Goal" :use (ts-rpair-live-domain (:instance ts-rpair-site-layout (step ,step))
        (:instance ts-rflat-the-rotation-history-contains-the-rounded-scalar-write (pc (ts-rpair-site bank ,step))))
    :cases ((eq bank :q))
    :in-theory (union-theories '(ts-rpair-site ts-rpair-start ts-rpair-duration ts-rpair-register ts-rd-dest ts-rd-b-p ts-rpair-add-constants
      member-equal car-cons cdr-cons (:e member-equal) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))))
(ts-rpair-divide 4 32 160 "b_q" ts-rpair-divide-b)
(ts-rpair-divide 5 160 288 "c_q" ts-rpair-divide-c)

(defun ts-rpair-dividend (odd even-cell odd-cell sine cosine)
 (let* ((first (ts-rpair-product even-cell (if odd sine cosine)))
        (second (ts-rpair-product odd-cell (if odd cosine sine))))
   (ts-ri-accumulate (if odd :add :sub) (ts-ri-accumulate :mul 0 first) second)))
(defun ts-rpair-initial-dividend (bank row odd pos pins prior ram tape)
 (ts-rpair-dividend odd (ts-rpair-input bank row 0 0 pins prior) (ts-rpair-input bank row 0 1 pins prior)
   (ts-rpair-coefficient t pos row ram tape) (ts-rpair-coefficient nil pos row ram tape)))
(local (defthmd ts-rpair-mul-value
 (equal (ts-ri-accumulate :mul a product) (loghead 64 (+ 0 product)))
 :hints (("Goal" :in-theory (enable ts-ri-accumulate)))))
(local (defthmd ts-rpair-accumulator-width
 (unsigned-byte-p 64 (ts-ri-accumulate op a product))
 :hints (("Goal" :in-theory (enable ts-ri-accumulate)))))
(local (defthmd ts-rpair-dividend-width
 (unsigned-byte-p 64 (ts-rpair-initial-dividend bank row odd pos pins prior ram tape))
 :hints (("Goal" :in-theory (union-theories '(ts-rpair-initial-dividend ts-rpair-dividend ts-rpair-accumulator-width) (theory 'minimal-theory))))))
(local (defthmd ts-rpair-product-width (unsigned-byte-p 64 (loghead 64 x))
 :hints (("Goal" :in-theory (enable unsigned-byte-p-of-loghead)))))
(local (defthmd ts-rpair-both-original-dividends
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior)
          (unsigned-byte-p 40 (ts-rpair-input bank row 0 0 pins prior)) (unsigned-byte-p 40 (ts-rpair-input bank row 0 1 pins prior)))
     (and (equal (ts-rpair-register bank row 16 "b_q" pins prior) (ts-rpair-initial-dividend bank row nil pos pins prior ram tape))
          (equal (ts-rpair-register bank row 32 "c_q" pins prior) (ts-rpair-initial-dividend bank row t pos pins prior ram tape))))
 :hints (("Goal" :use (ts-rpair-first-product ts-rpair-subtract-product ts-rpair-second-product ts-rpair-add-product
       (:instance ts-rpair-original-inputs (parity 0)) (:instance ts-rpair-original-inputs (parity 1)))
    :in-theory (union-theories '(ts-rpair-initial-dividend ts-rpair-dividend ts-rpair-mul-value ts-rpair-product-width ts-rpair-accumulator-width (:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-rpair-both-saturation-inputs-come-from-the-original-pair-and-trained-sine-and-cosine
 (let ((b (ts-rpair-register bank row 288 "b_q" pins prior)) (c (ts-rpair-register bank row 296 "c_q" pins prior)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior)
      (unsigned-byte-p 40 (ts-rpair-input bank row 0 0 pins prior)) (unsigned-byte-p 40 (ts-rpair-input bank row 0 1 pins prior)))
    (and (equal b (s14-div-result-word (ts-rpair-initial-dividend bank row nil pos pins prior ram tape) 16384))
         (equal c (s14-div-result-word (ts-rpair-initial-dividend bank row t pos pins prior ram tape) 16384))
         (unsigned-byte-p 64 b) (unsigned-byte-p 64 c))))
 :hints (("Goal" :use ((:instance ts-rpair-dividend-width (odd nil)) (:instance ts-rpair-dividend-width (odd t)) ts-rpair-both-original-dividends ts-rpair-keep-b-24 ts-rpair-keep-b-32 ts-rpair-divide-b ts-rpair-keep-b-288
      ts-rpair-keep-c-160 ts-rpair-divide-c ts-rpair-keep-c-296)
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))

(defun ts-rpair-saturated-word (v) (loghead 40 (logext 16 (ts-norm-reference-word v))))
(defun ts-rpair-result (odd even-cell odd-cell sine cosine)
 (ts-rpair-saturated-word (s14-div-result-word (ts-rpair-dividend odd even-cell odd-cell sine cosine) 16384)))
(defmacro ts-rpair-saturate (step first-clock last-clock parity name rule-name)
 `(local (defthmd ,rule-name
  (let ((v (ts-rpair-register bank row ,first-clock ,name pins prior)))
  (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 64 v)
                (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
     (equal (ts-rpair-word bank row ,last-clock observed probe pins prior)
        (if (and (equal observed bank) (equal probe (logapp 1 ,parity row))) (ts-rpair-saturated-word v)
             (ts-rpair-word bank row ,first-clock observed probe pins prior)))))
  :hints (("Goal" :use (ts-rpair-live-domain (:instance ts-rpair-site-layout (step ,step))
        (:instance ts-rflat-the-rotation-history-contains-the-saturated-cell-write (pc (ts-rpair-site bank ,step)) (bank observed)))
    :cases ((eq bank :q))
    :in-theory (union-theories '(ts-rpair-site ts-rpair-start ts-rpair-duration ts-rpair-register ts-rpair-word ts-rpair-saturated-word
        ts-rs-bank ts-rs-cell-index ts-rs-reference ts-rs-scalar ts-rpair-add-constants member-equal car-cons cdr-cons
        (:e member-equal) (:e car) (:e cdr) (:e consp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))))
(ts-rpair-saturate 6 288 296 0 "b_q" ts-rpair-saturate-even)
(ts-rpair-saturate 7 296 304 1 "c_q" ts-rpair-saturate-odd)
(defthmd ts-rpair-all-304-clocks-rotate-both-original-cells-and-preserve-every-other-projection-cell
 (let ((x (ts-rpair-input bank row 0 0 pins prior)) (y (ts-rpair-input bank row 0 1 pins prior))
       (sine (ts-rpair-coefficient t pos row ram tape)) (cosine (ts-rpair-coefficient nil pos row ram tape)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 40 x) (unsigned-byte-p 40 y)
      (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-rpair-word bank row 304 observed probe pins prior)
        (cond ((and (eq observed bank) (equal probe (logapp 1 1 row))) (ts-rpair-result t x y sine cosine))
              ((and (eq observed bank) (equal probe (logapp 1 0 row))) (ts-rpair-result nil x y sine cosine))
              (t (ts-rpair-word bank row 0 observed probe pins prior))))))
 :hints (("Goal" :use (ts-rpair-both-saturation-inputs-come-from-the-original-pair-and-trained-sine-and-cosine
      ts-rpair-saturate-even ts-rpair-saturate-odd ts-rpair-all-inputs-before-stores)
    :in-theory (union-theories '(ts-rpair-result ts-rpair-initial-dividend (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
