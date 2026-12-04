; Every individual ordinary-memory DI bit is the corresponding pin on the
; same 64-bit result bus in the native low-clock sample, including X and Z.
(in-package "SV")

(include-book "native-scratch-m1-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-var-physical-wire-name
 (stringp (m5d-kv-contact-bit prefix i))
 :hints (("Goal" :in-theory (enable m5d-kv-contact-bit m5d-kv-contact-path)))))

(defund s14-native-low-output-name-list () (strip-cars (cadr (s14-machine-tables))))

(assert-event (subsetp-equal (s14-scratch-address-names "result" 64) (s14-native-low-output-name-list)))

(local (defthmd s14-scratch-all-lower-result-names-from-registered-width
 (implies (and (natp bit) (natp width) (< bit width))
    (member-equal (m5d-kv-contact-bit prefix bit) (s14-scratch-address-names prefix width)))
 :hints (("Goal" :induct (s14-scratch-address-names prefix width)
 :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(defthmd s14-all-64-selected-result-wires-exist-in-the-native-machine
 (implies (and (natp bit) (< bit 64))
   (member-equal (m5d-kv-contact-bit "result" bit) (s14-native-low-output-name-list)))
 :hints (("Goal" :use ((:instance s14-scratch-all-lower-result-names-from-registered-width (prefix "result") (width 64))
  (:instance acl2::subsetp-member (acl2::a (m5d-kv-contact-bit "result" bit))
     (acl2::x (s14-scratch-address-names "result" 64)) (acl2::y (s14-native-low-output-name-list))))
 :in-theory (union-theories '((:e natp) (:e s14-scratch-address-names) (:e s14-native-low-output-name-list) (:e subsetp-equal))
  (theory 'minimal-theory)) :do-not-induct t)))

(defun s14-scratch-write-bits-are-result (bank n)
 (if (zp n) t
  (and (equal (nth (1- n) (nth 7 (s14-native-scratch-row bank))) (m5d-kv-contact-bit "result" (1- n)))
       (s14-scratch-write-bits-are-result bank (1- n)))))

(defun s14-scratch-all-result-inputs (rows)
 (if (endp rows) t
  (and (s14-scratch-write-bits-are-result (caar rows) (cadddr (car rows)))
       (s14-scratch-all-result-inputs (cdr rows)))))

(assert-event (s14-scratch-all-result-inputs acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-all-result-inputs-restrict-bank
 (implies (and (s14-scratch-all-result-inputs rows) (assoc-eq bank rows))
    (s14-scratch-write-bits-are-result bank (cadddr (assoc-eq bank rows))))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-all-result-inputs assoc-equal)
  (s14-scratch-write-bits-are-result))))))

(local (defthmd s14-scratch-individual-write-contact-is-result
 (implies (and (natp i) (< i n) (natp n) (s14-scratch-write-bits-are-result bank n))
   (equal (nth i (nth 7 (s14-native-scratch-row bank))) (m5d-kv-contact-bit "result" i)))
 :hints (("Goal" :induct (s14-scratch-write-bits-are-result bank n)
 :in-theory (e/d (s14-scratch-write-bits-are-result) (s14-native-scratch-row m5d-kv-contact-bit nth))))))

(local (defthmd s14-scratch-native-contact-includes-the-default-for-absent-names
 (equal (svex-eval (m5d-vg-contact name) (s14-public-native-base rst rx prior))
        (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 rst rx nil))))
 :hints (("Goal" :cases ((svex-lookup name (cadr (s14-machine-tables))))
   :use (m5d-vg-probe-is-the-real-low-half-clock-contact)
   :in-theory (union-theories '(m5d-vg-contact s14-public-native-base s14-public-base-env
    s14-native-half-clock svex-eval-of-svex-compose svex-rewrite-top-correct svex-eval-of-quoted
    svex-env-lookup-of-svex-alist-eval acons car-cons cdr-cons binary-append mv-nth (:e mv-nth)
    (:e svex-quote) (:e svex-kind) (:e svex-quote->val) (:e zp) (:e car) (:e cdr) (:e consp) (:e equal))
   (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-native-pin-total-low-snapshot
 (equal (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior))
        (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
 :hints (("Goal" :use ((:instance s14-scratch-native-contact-includes-the-default-for-absent-names (rst 1))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (m5d-vg-contact name))))
 :in-theory (union-theories '(m5d-kv-pre-pin) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-result-bank-width
 (let ((r (assoc-eq bank acl2::*s14-scratch-layout*)))
 (implies r (and (natp (cadddr r)) (<= (cadddr r) 64))))
 :hints (("Goal" :in-theory (union-theories '(assoc-equal (:e consp) (:e car) (:e cdr) (:e natp) (:e <))
 (theory 'minimal-theory))))))

(defthmd s14-every-real-ordinary-store-bit-is-the-sampled-result-wire
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (name (m5d-kv-contact-bit "result" bit))
        (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (implies (and r (natp bit) (< bit (cadddr r)))
   (equal (s14-scratch-logical-data-bit bank bit prior rx) (4vec-concat 1 (svex-env-lookup name snapshot) 0))))
 :hints (("Goal" :use ((:instance s14-scratch-all-result-inputs-restrict-bank (rows acl2::*s14-scratch-layout*))
   (:instance s14-scratch-individual-write-contact-is-result (i bit) (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))))
   
   (:instance s14-scratch-native-pin-total-low-snapshot (name (m5d-kv-contact-bit "result" bit)))
   (:instance s14-scratch-var-physical-wire-name (prefix "result") (i bit)) s14-scratch-result-bank-width)
  :in-theory (e/d (s14-scratch-logical-data-bit s14-native-scratch-direct-data (:e s14-scratch-address-present) (:e s14-scratch-all-result-inputs))
    (s14-scratch-all-result-inputs s14-scratch-write-bits-are-result s14-scratch-address-present
    s14-native-scratch-row m5d-kv-contact-bit m5d-kv-pre-pin 4vec-concat svex-env-lookup svex-eval svex-lookup
    s14-machine-tables s14-public-native-base s14-native-half-clock assoc-equal)) :do-not-induct t)))

(defun s14-native-store-result-projection (n snapshot)
 (if (zp n) 0 (let* ((off (1- n)) (v (svex-env-lookup (m5d-kv-contact-bit "result" off) snapshot)))
  (4vec-concat off (s14-native-store-result-projection off snapshot) (4vec-concat 1 v 0)))))

(defthmd s14-every-native-ordinary-store-word-is-its-true-low-result-bus
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (implies (and r (natp width) (<= width (cadddr r)))
   (equal (s14-scratch-logical-write-word bank width prior rx) (s14-native-store-result-projection width snapshot))))
 :hints (("Goal" :induct (s14-scratch-logical-write-word bank width prior rx)
 :in-theory (e/d (s14-native-store-result-projection s14-scratch-logical-write-word
   s14-every-real-ordinary-store-bit-is-the-sampled-result-wire)
  (assoc-equal s14-scratch-logical-data-bit svex-env-lookup m5d-kv-contact-bit 4vec-concat s14-native-half-clock)))))

(local (defthmd s14-scratch-slicing-a-wide-concatenation
 (implies (and (natp w) (natp off) (<= w off))
  (equal (4vec-concat w (4vec-concat off low high) 0) (4vec-concat w low 0)))
 :hints (("Goal" :in-theory (enable 4vec-concat bitops::loghead-of-logapp-split)))))

(local (defthmd s14-scratch-top-lane-ends-the-word
 (implies (natp off)
   (equal (4vec-concat (1+ off) (4vec-concat off a (4vec-concat 1 b 0)) 0)
          (4vec-concat off a (4vec-concat 1 b 0))))
 :hints (("Goal" :in-theory (enable 4vec-concat bitops::loghead-of-logapp-split)))))

(local (defthmd s14-scratch-result-self-width
 (implies (natp n) (equal (4vec-concat n (s14-native-store-result-projection n snapshot) 0)
                      (s14-native-store-result-projection n snapshot)))
 :hints (("Goal" :expand ((s14-native-store-result-projection n snapshot) (s14-native-store-result-projection 0 snapshot))
     :use ((:instance s14-scratch-top-lane-ends-the-word (off (1- n))
      (a (s14-native-store-result-projection (1- n) snapshot)) (b (svex-env-lookup (m5d-kv-contact-bit "result" (1- n)) snapshot))))
     :in-theory (e/d () (s14-native-store-result-projection svex-env-lookup m5d-kv-contact-bit 4vec-concat))
     :do-not-induct t))))

(local (defun s14-scratch-trace-one-bit-per-step (n) (if (zp n) 0 (1+ (s14-scratch-trace-one-bit-per-step (1- n))))))

(defthmd s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
 (implies (and (natp w) (natp n) (<= w n))
   (equal (4vec-concat w (s14-native-store-result-projection n snapshot) 0)
          (s14-native-store-result-projection w snapshot)))
 :hints (("Goal" :induct (s14-scratch-trace-one-bit-per-step n)
  :in-theory (e/d ((:induction s14-scratch-trace-one-bit-per-step) s14-scratch-slicing-a-wide-concatenation s14-scratch-result-self-width)
              (s14-native-store-result-projection svex-env-lookup m5d-kv-contact-bit 4vec-concat)))
 ("Subgoal *1/2" :cases ((equal w n)) :expand ((s14-native-store-result-projection n snapshot)))
 ("Subgoal *1/1" :expand ((s14-native-store-result-projection 0 snapshot) (s14-native-store-result-projection n snapshot) (s14-native-store-result-projection w snapshot)))))

(defthmd s14-all-528-ordinary-scratch-inputs-carry-the-low-bits-of-one-native-64-bit-writeback
 (let* ((r (assoc-eq bank acl2::*s14-scratch-layout*)) (width (cadddr r))
        (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (implies r (equal (nth 4 (s14-scratch-word-port bank prior rx))
       (4vec-concat width (s14-native-store-result-projection 64 snap) 0))))
 :hints (("Goal" :use ((:instance s14-every-native-ordinary-store-word-is-its-true-low-result-bus (width (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))))
    (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
       (w (cadddr (assoc-eq bank acl2::*s14-scratch-layout*))) (n 64) (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    s14-scratch-result-bank-width)
 :in-theory (union-theories '(s14-scratch-word-port nth (:e natp) (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons)
   (theory 'minimal-theory)) :do-not-induct t)))
