(in-package "SV")
(include-book "kv-depth" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "kv-mac" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (in-theory (disable s14-bit-next m5d-bank-clock m5d-bank-observe m5d-observe-native-step m5d-native-kv-step
                           m5d-actual-cache-pins m5d-mac-buses m5d-fetch-word bitops::logbit-to-logbitp)))
; sel, registered low-bank/high-bank words, low-bank/high-bank memory planes.
(defun m5d-kv-statep (s)
 (and (bitp (nth 0 s)) (unsigned-byte-p 16 (nth 1 s)) (unsigned-byte-p 16 (nth 2 s))))
(defun m5d-selected-q (s) (if (equal (nth 0 s) 1) (nth 2 s) (nth 1 s)))
(defun m5d-read-plane-banks (addr s)
 (if (equal (logbit 14 addr) 1) (m5d-bank-observe addr (nth 4 s)) (m5d-bank-observe addr (nth 3 s))))
(defun m5d-fitted-kv-clock (pins d s)
 (let* ((lo (m5d-bank-clock (nth 0 pins) (nth 1 pins) (nth 6 pins) (nth 7 pins) d (nth 1 s) (nth 3 s)))
        (hi (m5d-bank-clock (nth 2 pins) (nth 3 pins) (nth 6 pins) (nth 7 pins) d (nth 2 s) (nth 4 s)))
        (sel (s14-bit-next (nth 4 pins) (nth 5 pins) (nth 0 s))))
   (list sel (car lo) (car hi) (cadr lo) (cadr hi))))
(local (defthm m5d-fetch-word-width
 (implies (natp n) (unsigned-byte-p n (m5d-fetch-word n idx planes)))
 :hints (("Goal" :induct (m5d-fetch-word n idx planes)
           :in-theory (enable bitops::unsigned-byte-p** m5d-fetch-word)))))
(local (defthm m5d-bank-read-width
 (unsigned-byte-p 16 (car (m5d-bank-clock we re wa ra d q m)))
 :hints (("Goal" :use ((:instance m5d-fetch-word-width (n 16) (idx (loghead 14 ra)) (planes m))) :in-theory (e/d (m5d-bank-observe) (m5d-fetch-word-width))))))
(local (defthm m5d-good-clock
 (implies (and (m5d-kv-statep s) (m5d-pin-contract pins readp writep ra wa))
          (m5d-kv-statep (m5d-fitted-kv-clock pins d s)))
 :hints (("Goal" :use ((:instance m5d-true-selector (sel (nth 0 s))))
          :in-theory (e/d (m5d-kv-statep m5d-fitted-kv-clock m5d-pin-contract)
                           (m5d-observe-read-port))))))
(local (defthm m5d-clock-observations
  (and (equal (m5d-selected-q (m5d-fitted-kv-clock pins d s))
              (car (m5d-observe-native-step pins d (nth 0 s) (nth 1 s) (nth 2 s) (nth 3 s) (nth 4 s) idx)))
       (equal (m5d-read-plane-banks idx (m5d-fitted-kv-clock pins d s))
              (cadr (m5d-observe-native-step pins d (nth 0 s) (nth 1 s) (nth 2 s) (nth 3 s) (nth 4 s) idx))))
  :hints (("Goal" :in-theory (enable m5d-selected-q m5d-read-plane-banks m5d-fitted-kv-clock m5d-observe-native-step)))
  :rule-classes nil))
(defun m5d-cache-at-age (valuep age ell pos i j k d s)
 (m5d-fitted-kv-clock (m5d-actual-cache-pins valuep (if valuep 51 43) age ell pos i j k 1 1 0 1) d s))
(defun m5d-cache-coordinate-p (ell pos i j k)
 (and (unsigned-byte-p 3 ell) (< ell 5) (unsigned-byte-p 7 pos)
      (unsigned-byte-p 3 i) (unsigned-byte-p 7 j) (<= j pos) (unsigned-byte-p 3 k)))
(local (defthm m5d-read-controls-legal
 (implies (and (m5d-cache-coordinate-p ell pos i j k) (unsigned-byte-p 7 age))
          (m5d-coordinate-p (if valuep 51 43) age ell pos i j k 1 1 0 1))
 :hints (("Goal" :in-theory (enable m5d-cache-coordinate-p m5d-coordinate-p)))))
(local (in-theory (disable m5d-kv-statep m5d-fitted-kv-clock m5d-selected-q m5d-read-plane-banks m5d-coordinate-p m5d-cache-coordinate-p m5d-pin-contract)))
(local (defthm m5d-read-site-reference
 (equal (m5d-reference-cache-cycle valuep (if valuep 51 43) age ell pos i j k 1 1 0 1)
        (list (equal age 0) nil (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k) (+ (* 4096 ell) (* 32 pos) i)))
 :hints (("Goal" :cases (valuep) :in-theory (enable m5d-reference-cache-cycle)))))
(local (defthm m5d-read-site-pins
 (implies (and (m5d-cache-coordinate-p ell pos i j k) (unsigned-byte-p 7 age))
   (m5d-pin-contract (m5d-actual-cache-pins valuep (if valuep 51 43) age ell pos i j k 1 1 0 1)
                  (equal age 0) nil (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k) (+ (* 4096 ell) (* 32 pos) i)))
 :hints (("Goal" :use (m5d-read-controls-legal
       (:instance m5d-actual-cache-contract (pc (if valuep 51 43)) (rst 1) (busy 1) (fault 0) (permit 1)))
       :in-theory (union-theories '(m5d-read-site-reference nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                  (theory 'minimal-theory))))
 :rule-classes nil))
(local (defthm m5d-read-state-widths
 (implies (m5d-kv-statep s) (and (bitp (nth 0 s)) (unsigned-byte-p 16 (nth 1 s)) (unsigned-byte-p 16 (nth 2 s))))
 :hints (("Goal" :in-theory (enable m5d-kv-statep))) :rule-classes nil))
(local (defthm m5d-sampled-output-at-age
 (implies (and (m5d-cache-coordinate-p ell pos i j k) (unsigned-byte-p 7 age) (m5d-kv-statep s))
  (let ((next (m5d-cache-at-age valuep age ell pos i j k d s)))
   (and (m5d-kv-statep next)
        (equal (m5d-selected-q next)
               (if (equal age 0) (m5d-read-plane-banks (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k) s)
                 (m5d-selected-q s))))))
 :hints (("Goal"
          :use (m5d-read-controls-legal m5d-read-site-pins m5d-read-state-widths
                (:instance m5d-fitted-kv-runtime-read-write-and-frame (sel (nth 0 s)) (q0 (nth 1 s)) (q1 (nth 2 s))
                    (m0 (nth 3 s)) (m1 (nth 4 s)) (idx 0) (pc (if valuep 51 43)) (rst 1) (busy 1) (fault 0) (permit 1))
                (:instance m5d-clock-observations (idx 0)
                  (pins (m5d-actual-cache-pins valuep (if valuep 51 43) age ell pos i j k 1 1 0 1)))
                (:instance m5d-good-clock (pins (m5d-actual-cache-pins valuep (if valuep 51 43) age ell pos i j k 1 1 0 1))
                    (ra (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k)) (wa (+ (* 4096 ell) (* 32 pos) i))
                    (readp (equal age 0)) (writep nil)))
          :in-theory (union-theories '(m5d-selected-q m5d-read-plane-banks m5d-read-site-reference
                       m5d-cache-at-age nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal) (:e unsigned-byte-p))
                      (theory 'minimal-theory))))
 :rule-classes nil))
; The computation samples the cache at age zero, holds through age one and
; exposes the signed addressed word with CE asserted at age two.
(defthm m5d-cache-addressed-word-on-multiplier-at-age-two
 (implies (and (m5d-cache-coordinate-p ell pos i j k) (m5d-kv-statep s))
  (let* ((s1 (m5d-cache-at-age valuep 0 ell pos i j k d0 s))
         (s2 (m5d-cache-at-age valuep 1 ell pos i j k d1 s1))
         (addr (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k)))
   (equal (m5d-mac-buses valuep 2 1 0 1 1 (nth 0 s2) (nth 1 s2) (nth 2 s2))
          (list 1 (loghead 36 (logext 16 (m5d-read-plane-banks addr s)))))))
 :hints (("Goal"
           :use ((:instance m5d-sampled-output-at-age (age 0) (d d0))
                 (:instance m5d-sampled-output-at-age (age 1) (d d1) (s (m5d-cache-at-age valuep 0 ell pos i j k d0 s)))
                 (:instance m5d-selected-kv-word-feeds-both-physical-multipliers
                   (age 2) (busy 1) (fault 0) (permit 1) (rst 1)
                   (sel (nth 0 (m5d-cache-at-age valuep 1 ell pos i j k d1 (m5d-cache-at-age valuep 0 ell pos i j k d0 s))))
                   (bank0 (nth 1 (m5d-cache-at-age valuep 1 ell pos i j k d1 (m5d-cache-at-age valuep 0 ell pos i j k d0 s))))
                   (bank1 (nth 2 (m5d-cache-at-age valuep 1 ell pos i j k d1 (m5d-cache-at-age valuep 0 ell pos i j k d0 s))))))
           :in-theory (e/d (m5d-kv-statep m5d-selected-q) (m5d-cache-at-age)) ))
 :rule-classes nil)
