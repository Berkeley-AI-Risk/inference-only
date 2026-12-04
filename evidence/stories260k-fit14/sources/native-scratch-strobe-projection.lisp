; Individual read/write enables of all physical ordinary banks are bit
; projections of the exact 94-bit observer mask from the full native board.
(in-package "SV")

(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "observer-fetch-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s14-scratch-report-named-bit
 (implies (and (stringp name) (bitp (s14-probe-bit name snap)))
  (equal (s14-probe-bit name snap) (svex-env-lookup name snap)))
 :hints (("Goal" :in-theory (enable s14-probe-bit svex-env-lookup svex-env-boundp hons-get hons-assoc-equal
      4vec-fix 4vec-p bitp svar-fix svar-p)))))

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

(defun s14-scratch-lane-position (bank rows)
 (if (endp rows) 0 (if (eq bank (caar rows)) 0 (1+ (s14-scratch-lane-position bank (cdr rows))))))

(local (defthmd s14-scratch-strobe-low-pair-values
 (implies (and (bitp r) (bitp w) (natp hi))
  (and (equal (logbit 0 (logapp 2 (+ r (* 2 w)) hi)) r)
       (equal (logbit 1 (logapp 2 (+ r (* 2 w)) hi)) w)))
 :hints (("Goal" :cases ((equal r 1) (equal w 1))
 :in-theory (enable bitp logbit bitops::logbitp-of-logapp-split)))))

(local (defthmd s14-scratch-strobe-higher-pair-values
 (implies (natp i) (equal (logbit (+ 2 i) (logapp 2 mixed hi)) (logbit i hi)))
 :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logapp-split)))))

(local (defthmd s14-scratch-strobe-pair-at-offset-zero
 (implies (and (bitp r) (bitp w))
    (and (equal (bool->bit (logbitp 0 (+ r (* 2 w)))) r)
         (equal (bool->bit (logbitp 1 (+ r (* 2 w)))) w)))
 :hints (("Goal" :cases ((equal r 1) (equal w 1)) :in-theory (enable bitp)))))

(local (defthmd s14-scratch-lane-enable-from-packed-sample
 (let ((row (assoc-eq bank rows)) (mask (s14-sampled-storage-strobes rows snap))
       (bit (+ (if wr 1 0) (* 2 (s14-scratch-lane-position bank rows)))))
  (implies (and row (natp mask)) (equal (s14-probe-bit (nth (if wr 3 2) row) snap) (logbit bit mask))))
 :hints (("Goal" :induct (s14-scratch-lane-position bank rows) :expand ((s14-sampled-storage-strobes rows snap))
 :in-theory (e/d (s14-scratch-lane-position s14-sampled-storage-strobes assoc-equal s14-scratch-strobe-low-pair-values
   s14-scratch-strobe-higher-pair-values s14-scratch-strobe-pair-at-offset-zero) (logbit s14-probe-bit logapp nth bitp))))))

(local (defthmd s14-scratch-strobe-contact-names-are-proper-wires
 (let ((r (s14-native-scratch-row bank)))
  (implies (assoc-eq bank acl2::*s14-scratch-layout*) (and r (stringp (nth 2 r)) (stringp (nth 3 r)))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-scratch-row assoc-equal (:e nth) (:e stringp)
    (:e consp) (:e car) (:e cdr) (:e equal)) (theory 'minimal-theory)) :do-not-induct t))))

(local (defthmd s14-scratch-single-strobe-mask-digit-is-boolean
 (bitp (logbit i mask)) :hints (("Goal" :in-theory (enable logbit bitp)))))

(defthmd s14-native-ordinary-strobes-are-exactly-the-reported-94-bit-mask-bits
 (let* ((snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))) (mask (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* snap))
      (idx (* 2 (s14-scratch-lane-position bank acl2::*s14-native-event-lanes*))))
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp mask))
     (and (equal (s14-scratch-write-physical-enable bank prior rx) (logbit (+ 1 idx) mask))
          (equal (s14-scratch-sampled-read-enable bank prior rx) (logbit idx mask)))))
 :hints (("Goal" :use ((:instance s14-scratch-lane-enable-from-packed-sample
   (rows acl2::*s14-native-event-lanes*) (wr nil) (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (:instance s14-scratch-lane-enable-from-packed-sample
   (rows acl2::*s14-native-event-lanes*) (wr t) (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (:instance s14-scratch-report-named-bit (name (nth 2 (s14-native-scratch-row bank))) (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  (:instance s14-scratch-report-named-bit (name (nth 3 (s14-native-scratch-row bank))) (snap (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
    s14-scratch-strobe-contact-names-are-proper-wires)
 :in-theory (union-theories '(s14-scratch-write-physical-enable s14-scratch-sampled-read-enable m5d-kv-probe-bit s14-native-scratch-row
       s14-scratch-native-pin-total-low-snapshot s14-scratch-single-strobe-mask-digit-is-boolean
        acl2::unicity-of-0 acl2::fix (:e equal) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
