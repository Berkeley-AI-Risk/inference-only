; Connect the fitted scalar storage and operand registers to the corresponding
; exact bits of the already authenticated 94-port observer sample.
(in-package "SV")

(include-book "native-scalar-m1-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-scheduled-port-masks" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s14-scalar-strobe-low-pair-values
 (implies (and (bitp r) (bitp w) (natp hi))
  (and (equal (logbit 0 (logapp 2 (+ r (* 2 w)) hi)) r)
       (equal (logbit 1 (logapp 2 (+ r (* 2 w)) hi)) w)))
 :hints (("Goal" :cases ((equal r 1) (equal w 1))
 :in-theory (enable bitp logbit bitops::logbitp-of-logapp-split)))))

(local (defthmd s14-scalar-strobe-higher-pair-values
 (implies (natp i) (equal (logbit (+ 2 i) (logapp 2 mixed hi)) (logbit i hi)))
 :hints (("Goal" :in-theory (enable logbit bitops::logbitp-of-logapp-split)))))

(local (defthmd s14-scalar-strobe-pair-at-offset-zero
 (implies (and (bitp r) (bitp w))
    (and (equal (bool->bit (logbitp 0 (+ r (* 2 w)))) r)
         (equal (bool->bit (logbitp 1 (+ r (* 2 w)))) w)))
 :hints (("Goal" :cases ((equal r 1) (equal w 1)) :in-theory (enable bitp)))))

(local (defthmd s14-scalar-lane-enable-from-packed-sample
 (let ((row (assoc-eq bank rows)) (mask (s14-sampled-storage-strobes rows snap))
       (bit (+ (if wr 1 0) (* 2 (s14-scratch-lane-position bank rows)))))
  (implies (and row (natp mask)) (equal (s14-probe-bit (nth (if wr 3 2) row) snap) (logbit bit mask))))
 :hints (("Goal" :induct (s14-scratch-lane-position bank rows) :expand ((s14-sampled-storage-strobes rows snap))
 :in-theory (e/d (s14-scratch-lane-position s14-sampled-storage-strobes assoc-equal s14-scalar-strobe-low-pair-values
   s14-scalar-strobe-higher-pair-values s14-scalar-strobe-pair-at-offset-zero) (logbit s14-probe-bit logapp nth bitp))))))

(local
 (defthmd s14-observed-scalar-strobes-are-named-wires-in-the-fitted-catalog
   (let ((row (s14-scalar-native-lane bank)))
     (implies (assoc-eq bank *s14-physical-scalar-registers*)
       (and row (stringp (nth 2 row)) (stringp (nth 3 row)))))
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal (:e s14-scalar-native-lane) (:e nth)
          (:e stringp) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-an-observed-named-bit-is-the-numeric-value-in-the-same-snapshot
   (implies (and (stringp name) (bitp (s14-probe-bit name snap)))
     (equal (svex-env-lookup name snap) (s14-probe-bit name snap)))
   :hints (("Goal" :in-theory (enable s14-probe-bit svex-env-lookup svex-env-boundp
        hons-get hons-assoc-equal 4vec-fix 4vec-p bitp svar-fix svar-p)))))

(local
 (defthmd s14-fitted-mask-single-digit-is-a-bit
   (bitp (logbit i mask))
   :hints (("Goal" :in-theory (enable logbit bitp)))))

(defthmd s14-a-binary-observed-storage-mask-supplies-the-actual-scalar-port-strobes
  (let* ((pre (s14-public-native-pre prior rst rx))
         (mask (s14-sampled-storage-strobes acl2::*s14-native-event-lanes* pre))
         (word (s14-scalar-clock-word bank prior rst rx)))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (natp mask))
      (and (equal (car word) (logbit (s14-scheduled-scratch-strobe-bit bank nil) mask))
           (equal (cadr word) (logbit (s14-scheduled-scratch-strobe-bit bank t) mask)))))
  :hints (("Goal"
    :use (s14-observed-scalar-strobes-are-named-wires-in-the-fitted-catalog
          (:instance s14-scalar-lane-enable-from-packed-sample
            (rows acl2::*s14-native-event-lanes*) (wr nil) (snap (s14-public-native-pre prior rst rx)))
          (:instance s14-scalar-lane-enable-from-packed-sample
            (rows acl2::*s14-native-event-lanes*) (wr t) (snap (s14-public-native-pre prior rst rx)))
          (:instance s14-an-observed-named-bit-is-the-numeric-value-in-the-same-snapshot
            (name (nth 2 (s14-scalar-native-lane bank))) (snap (s14-public-native-pre prior rst rx)))
          (:instance s14-an-observed-named-bit-is-the-numeric-value-in-the-same-snapshot
            (name (nth 3 (s14-scalar-native-lane bank))) (snap (s14-public-native-pre prior rst rx))))
    :in-theory (union-theories '(s14-scalar-clock-word s14-scalar-native-lane s14-native-strobe-catalog
          s14-scheduled-scratch-strobe-bit s14-fitted-mask-single-digit-is-a-bit
          s14-public-native-pre s14-native-observed-rise s14-half-clock-has-pair-shape
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) acl2::unicity-of-0 acl2::fix car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
