; The word memory's addresses are the values on the independent signed
; low-clock observer pins. Natural-number reports entail a physical bit for
; every position, without assuming their values or their decoded address.
(in-package "SV")

(include-book "native-scratch-word-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "observer-lanes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s14-scratch-vector-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))

(local (defthmd s14-scratch-contact-delivers-low-snapshot
 (implies (svex-lookup name (cadr (s14-machine-tables)))
  (equal (svex-eval (m5d-kv-pre-pin name) (s14-public-native-base 1 rx prior))
         (svex-env-lookup name (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
 :hints (("Goal" :use ((:instance m5d-vg-probe-is-the-real-low-half-clock-contact (rst 1))
    (:instance m5d-kv-specialization-respects-the-actual-native-parameter-environment (term (m5d-vg-contact name))))
 :in-theory (union-theories '(m5d-kv-pre-pin) (theory 'minimal-theory)) :do-not-induct t))))

(defun s14-scratch-address-names (prefix n)
 (if (zp n) nil (append (s14-scratch-address-names prefix (1- n)) (list (m5d-kv-contact-bit prefix (1- n))))))

(defun s14-scratch-address-present (prefix n)
 (if (zp n) t (and (svex-lookup (m5d-kv-contact-bit prefix (1- n)) (cadr (s14-machine-tables)))
                    (s14-scratch-address-present prefix (1- n)))))

(local (defthm s14-scratch-one-nonnumeric-report-value
 (implies (not (natp (s14-probe-word names snapshot))) (equal (s14-probe-word names snapshot) :unobserved))
 :rule-classes nil :hints (("Goal" :expand ((s14-probe-word names snapshot))
     :in-theory (e/d (bitp natp) (s14-probe-bit s14-probe-word))))))

(local (defthmd s14-scratch-report-append
 (let* ((a (s14-probe-word first snapshot)) (b (s14-probe-word last snapshot)))
 (equal (s14-probe-word (append first last) snapshot)
   (if (and (natp a) (natp b)) (+ a (* (expt 2 (len first)) b)) :unobserved)))
 :hints (("Goal" :induct (len first) :in-theory (e/d (s14-probe-word len expt natp bitp)
  (s14-probe-bit)))
 ("Subgoal *1/2" :use ((:instance s14-scratch-one-nonnumeric-report-value (names last)))))))

(local (defthmd s14-scratch-report-single
 (let ((v (s14-probe-bit name snap)))
  (equal (s14-probe-word (list name) snap) (if (bitp v) v :unobserved)))
 :hints (("Goal" :in-theory (e/d (s14-probe-word bitp) (s14-probe-bit))))))

(local (defthmd s14-scratch-address-name-count
 (equal (len (s14-scratch-address-names prefix n)) (nfix n))
 :hints (("Goal" :induct (s14-scratch-address-names prefix n) :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local (defthmd s14-scratch-natural-report-fits
 (implies (natp (s14-probe-word names snapshot))
  (unsigned-byte-p (len names) (s14-probe-word names snapshot)))
 :hints (("Goal" :induct (len names) :in-theory (e/d (s14-probe-word unsigned-byte-p integer-range-p len expt natp bitp)
   (s14-probe-bit))))))

(local (defthmd s14-scratch-numeric-high-concat
 (implies (and (natp n) (unsigned-byte-p n low) (bitp high))
  (equal (4vec-concat n low high) (+ low (* (expt 2 n) high))))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec-p logapp ash bitp)))))

(local (defthmd s14-scratch-report-named-bit
 (implies (and (stringp name) (bitp (s14-probe-bit name snap)))
  (equal (s14-probe-bit name snap) (svex-env-lookup name snap)))
 :hints (("Goal" :in-theory (enable s14-probe-bit svex-env-lookup svex-env-boundp hons-get hons-assoc-equal
      4vec-fix 4vec-p bitp svar-fix svar-p)))))

(local (defthmd s14-scratch-concat-term-eval
 (implies (natp n)
 (equal (svex-eval (svex-call 'concat (list n low high)) env)
        (4vec-concat n (svex-eval low env) (svex-eval high env))))
 :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply svex-kind svex-quote->val)))))

(local (defthmd s14-scratch-var-physical-wire-name
 (stringp (m5d-kv-contact-bit prefix i))
 :hints (("Goal" :in-theory (enable m5d-kv-contact-bit m5d-kv-contact-path)))))

(local (defthmd s14-scratch-report-word-at-first-half-clock
 (let* ((snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
       (word (s14-probe-word (s14-scratch-address-names prefix n) snap)))
 (implies (and (natp n) (natp word) (s14-scratch-address-present prefix n))
  (equal (svex-eval (m5d-kv-pre-word prefix n) (s14-public-native-base 1 rx prior)) word)))
 :hints (("Goal" :induct (s14-scratch-address-names prefix n)
  :in-theory (e/d (s14-scratch-address-names m5d-kv-pre-word s14-scratch-address-present
     s14-scratch-report-append s14-scratch-report-single s14-scratch-address-name-count s14-scratch-concat-term-eval)
   (svex-eval s14-probe-word s14-probe-bit s14-native-half-clock s14-public-native-base s14-machine-tables
    svex-lookup m5d-kv-pre-pin m5d-kv-contact-bit 4vec-concat expt s14-scratch-numeric-high-concat)))
  ("Subgoal *1/1" :expand ((s14-probe-word nil (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
  ("Subgoal *1/2" :use ((:instance s14-scratch-contact-delivers-low-snapshot (name (m5d-kv-contact-bit prefix (1- n))))
    (:instance s14-scratch-report-named-bit (name (m5d-kv-contact-bit prefix (1- n)))
          (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    (:instance s14-scratch-natural-report-fits (names (s14-scratch-address-names prefix (1- n))) (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    (:instance s14-scratch-numeric-high-concat (n (1- n))
      (low (s14-probe-word (s14-scratch-address-names prefix (1- n)) (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
      (high (s14-probe-bit (m5d-kv-contact-bit prefix (1- n)) (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
    (:instance s14-scratch-var-physical-wire-name (i (1- n))))))))

(defun s14-scratch-bus-name (bank writep)
 (concatenate 'string (str::downcase-string (symbol-name bank)) (if writep "_wa" "_ra")))

(defun s14-scratch-row-address-names (bank writep)
 (nth (if writep 5 4) (s14-native-scratch-row bank)))

(defun s14-scratch-row-names-routed (bank writep)
 (let* ((names (s14-scratch-row-address-names bank writep)) (n (len names)) (prefix (s14-scratch-bus-name bank writep)))
 (and (equal (s14-scratch-address-names prefix n) names) (s14-scratch-address-present prefix n))))

(defun s14-scratch-checked-address-name-table (rows)
 (if (endp rows) t (and (s14-scratch-row-names-routed (caar rows) nil) (s14-scratch-row-names-routed (caar rows) t)
                         (s14-scratch-checked-address-name-table (cdr rows)))))

(assert-event (s14-scratch-checked-address-name-table acl2::*s14-scratch-layout*))

(local (defthmd s14-scratch-all-rows-are-named-by-their-architectural-buses
 (implies (and (s14-scratch-checked-address-name-table rows) (assoc-eq bank rows) (booleanp writep))
  (s14-scratch-row-names-routed bank writep))
 :hints (("Goal" :induct (len rows) :in-theory (e/d (s14-scratch-checked-address-name-table assoc-equal booleanp)
  (s14-scratch-row-names-routed))))))

(defthmd s14-scratch-address-in-the-native-word-memory-is-the-observed-physical-address
 (let* ((names (s14-scratch-row-address-names bank writep)) (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
        (value (s14-probe-word names snap)))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (booleanp writep) (natp value))
   (equal (s14-scratch-logical-port-address bank writep prior rx) value)))
 :hints (("Goal" :use ((:instance s14-scratch-all-rows-are-named-by-their-architectural-buses (rows acl2::*s14-scratch-layout*))
   (:instance s14-scratch-report-word-at-first-half-clock (prefix (s14-scratch-bus-name bank writep))
             (n (len (s14-scratch-row-address-names bank writep)))))
 :in-theory (union-theories '(s14-scratch-logical-port-address s14-scratch-logical-address-term
     s14-scratch-bus-name s14-scratch-row-address-names s14-scratch-row-names-routed svex-rewrite-top-correct
     (:e s14-scratch-checked-address-name-table) (:type-prescription len) natp)
   (theory 'minimal-theory)) :do-not-induct t)))
