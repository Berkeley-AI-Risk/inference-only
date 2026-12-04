; Project the original M1 named address from every fitted memory row and both directions.
(in-package "SV")
(include-book "snapshot-address-bits" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-snapshot-address-drop (n packed)
 (if (zp n) (4vec-fix packed) (s14-snapshot-address-drop (1- n) (4vec-rsh 1 packed))))
(defun s14-snapshot-address-value (n packed)
 (if (zp n) 0
  (let ((bit (4vec-zero-ext 1 packed)) (high (s14-snapshot-address-value (1- n) (4vec-rsh 1 packed))))
   (if (and (bitp bit) (natp high)) (+ bit (* 2 high)) :unobserved))))
(defun s14-snapshot-decode-selected-address (n write rows packed)
 (if (endp rows) nil
  (let* ((lane (car rows)) (r (len (nth 4 lane))) (w (len (nth 5 lane)))
         (next (s14-snapshot-address-drop r packed)))
    (if (zp n)
       (let ((addr (if write (s14-snapshot-address-value w next) (s14-snapshot-address-value r packed))))
         (s14-probe-address (car lane) (if (natp addr) (+ addr (nfix (nth 1 lane))) :unobserved)))
      (s14-snapshot-decode-selected-address (1- n) write (cdr rows) (s14-snapshot-address-drop w next))))))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "centaur/sv/svex/rsh-concat" :dir :system))
(local (defthm s14-snapshot-logapp-pair-identity
 (equal (equal (logapp w x1 y1) (logapp w x2 y2))
        (and (equal (ifix y1) (ifix y2)) (equal (loghead w x1) (loghead w x2))))
 :hints ((acl2::logbitp-reasoning :prune-examples nil))))
(local (defthm s14-snapshot-native-pushed-address-bit-drops
 (equal (4vec-rsh 1 (4vec-concat 1 a b)) (4vec-fix b))
 :hints (("Goal" :use ((:instance 4vec-rsh-of-concat (sh 1) (w 1) (x a) (y b))) :in-theory (enable 4vec-rsh 4vec-shift-core)))))
(local (defthm s14-snapshot-binary-concat-rails
 (equal (4vec-concat 1 a b)
        (4vec (logapp 1 (4vec->upper a) (4vec->upper b)) (logapp 1 (4vec->lower a) (4vec->lower b))))
 :hints (("Goal" :in-theory (e/d (4vec-concat) (4vec 4vec->upper 4vec->lower logapp))))))
(local (defthm s14-snapshot-low-address-rails
 (equal (4vec-zero-ext 1 a) (4vec (loghead 1 (4vec->upper a)) (loghead 1 (4vec->lower a))))
 :hints (("Goal" :in-theory (e/d (4vec-zero-ext) (4vec 4vec->upper 4vec->lower loghead))))))
(local (defthm s14-snapshot-pushed-address-bit-appears
 (equal (4vec-zero-ext 1 (4vec-concat 1 a b)) (4vec-zero-ext 1 a))
 :hints (("Goal" :in-theory (disable 4vec-zero-ext 4vec-concat 4vec 4vec->upper 4vec->lower loghead logapp)))))
(local (in-theory (disable s14-snapshot-binary-concat-rails s14-snapshot-low-address-rails)))
(local (defthm s14-snapshot-address-low-known
 (and (equal (bitp (4vec-zero-ext 1 (s14-snapshot-observation-bit b))) (bitp b))
      (implies (bitp b) (equal (4vec-zero-ext 1 (s14-snapshot-observation-bit b)) b)))
 :hints (("Goal" :cases ((equal b 0) (equal b 1)) :in-theory (enable bitp s14-snapshot-observation-bit)))))
(local (defthm s14-snapshot-address-record-is-four-vector (4vec-p (s14-snapshot-record-addresses n pre tail))
 :hints (("Goal" :induct (len n) :in-theory (enable s14-snapshot-record-addresses)))))
(local (defthm s14-snapshot-address-record-append
 (equal (s14-snapshot-record-addresses (append first second) pre tail)
        (s14-snapshot-record-addresses first pre (s14-snapshot-record-addresses second pre tail)))
 :hints (("Goal" :induct (len first) :in-theory (enable s14-snapshot-record-addresses)))))
(local (defthm s14-snapshot-drop-one-recorded-public-word
 (equal (s14-snapshot-address-drop (len names) (s14-snapshot-record-addresses names pre tail)) (4vec-fix tail))
 :hints (("Goal" :induct (len names) :in-theory (e/d (s14-snapshot-address-drop s14-snapshot-record-addresses len)
                                       (4vec-rsh 4vec-concat s14-probe-bit))))))
(local (defthm s14-snapshot-decode-one-recorded-public-word
 (equal (s14-snapshot-address-value (len names) (s14-snapshot-record-addresses names pre tail))
        (s14-probe-word names pre))
 :hints (("Goal" :induct (len names) :in-theory (e/d (s14-snapshot-address-value s14-snapshot-record-addresses s14-probe-word len)
                                       (4vec-rsh 4vec-concat 4vec-zero-ext s14-probe-bit s14-snapshot-observation-bit))))))
(local (defthm s14-snapshot-declared-row-unroll
 (implies (consp rows)
  (equal (s14-snapshot-record-addresses (s14-snapshot-layout-address-wires rows) pre tail)
   (s14-snapshot-record-addresses (nth 4 (car rows)) pre (s14-snapshot-record-addresses (nth 5 (car rows)) pre
      (s14-snapshot-record-addresses (s14-snapshot-layout-address-wires (cdr rows)) pre tail)))))
 :hints (("Goal" :expand (s14-snapshot-layout-address-wires rows)
     :in-theory (union-theories '(s14-snapshot-address-record-append) (theory 'minimal-theory))))))
(defun s14-snapshot-row-index-induction (n rows)
 (if (or (endp rows) (zp n)) nil (s14-snapshot-row-index-induction (1- n) (cdr rows))))
(defthmd s14-snapshot-decoded-port-selects-the-original-lane-address
 (implies (and (natp n) (< n (len rows)))
  (equal (s14-snapshot-decode-selected-address n write rows
                (s14-snapshot-record-addresses (s14-snapshot-layout-address-wires rows) pre tail))
         (s14-lane-address (nth n rows) write pre)))
 :hints (("Goal" :induct (s14-snapshot-row-index-induction n rows)
    :expand ((nth n rows) (:free (idx sel packed) (s14-snapshot-decode-selected-address idx sel rows packed)))
    :in-theory (e/d (s14-lane-address s14-snapshot-declared-row-unroll)
       (s14-snapshot-decode-selected-address s14-snapshot-address-drop s14-snapshot-address-value 
         s14-snapshot-record-addresses s14-snapshot-layout-address-wires s14-probe-word s14-probe-address nth)))))
(defthmd s14-all-47-ordered-read-and-write-addresses-are-computed-from-independent-native-inputs
 (let ((env (s14-snapshot-state-env prior rst rx)) (rows (s14-native-strobe-catalog)))
  (implies (and (natp n) (< n (len rows)) (s14-snapshot-byte-sources-p env (s14-snapshot-address-quality-types)))
   (equal (s14-lane-address (nth n rows) write (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil)))
          (s14-snapshot-decode-selected-address n write rows (svex-eval (s14-snapshot-predicted-address-word) env)))))
 :hints (("Goal" :use (s14-all-555-native-clocked-address-pins-match-independent-regional-address-generation
        (:instance s14-snapshot-decoded-port-selects-the-original-lane-address (rows (s14-native-strobe-catalog))
             (pre (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))) (tail 0)))
      :in-theory (union-theories '(s14-snapshot-original-address-contacts) (theory 'minimal-theory)))))

; Hold the board state fixed while changing only the sampled X enable or its address bit.
(defun s14-snapshot-controller-reg (name)
 (make-svar :name (cons "core" name) :delay 1))
(defun s14-snapshot-pc3-physical-controls ()
 (b* ((old (s14-native-cold nil))
      (prior (list* (cons (s14-snapshot-controller-reg "pc") 3)
                    (cons (s14-snapshot-controller-reg "age") 0)
                    (cons (s14-snapshot-controller-reg "weight_ii") 1)
                    (cons (make-svar :name "busy_Z" :delay 1) 1) old))
      ((mv & pre) (s14-native-half-clock prior 0 1 1 nil))
      (rows (s14-native-strobe-catalog)) (x (nth 9 rows))
      (strobe (nth 2 x)) (lsb (car (nth 4 x)))
      (strobe-fault (acons strobe (- 1 (s14-probe-bit strobe pre)) pre))
      (address-fault (acons lsb (- 1 (s14-probe-bit lsb pre)) pre))
      (env (s14-snapshot-state-env prior 1 1))
      (expected-strobes (s14-snapshot-classify-strobes (svex-eval (s14-snapshot-reference-mask-expression) env)))
      (expected-address (s14-snapshot-decode-selected-address 9 nil rows (svex-eval (s14-snapshot-predicted-address-word) env))))
  (list (car x) strobe (s14-probe-bit strobe pre)
        (s14-sampled-storage-strobes rows pre) (s14-sampled-storage-strobes rows strobe-fault) expected-strobes
        lsb (s14-lane-address x nil pre) (s14-lane-address x nil address-fault) expected-address)))
(assert-event
 (equal (s14-snapshot-pc3-physical-controls)
        '(:x "chip/service/core/x_re_20" 1 262148 4 262148
          "chip/service/core/x_ra[0]" (:x 1) (:x 0) (:x 1))))
