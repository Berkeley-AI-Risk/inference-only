; Identify each score MAC in the original finite pin stream and apply its signed physical RAM update there.
(in-package "SV")
(include-book "fitted-trained-attention-score-traversal" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "std/lists/nth" :dir :system))

; The countdown is unique at a fixed tape position.  Thus a requested address
; and MAC component can be located in the original pins without running an interpreter.
(defun ts-aslot-digits (pc age head col inner) (list pc age head col inner))
(local (fgl::def-fgl-thm ts-aslot-unique-rank-bits
 (let ((pc (+ 40 (loghead 2 pc1))) (age (loghead 3 a1)) (head (loghead 3 h1)) (col (loghead 7 j1)) (inner (loghead 3 k1))
       (other (+ 40 (loghead 2 pc2))) (age2 (loghead 3 a2)) (head2 (loghead 3 h2)) (col2 (loghead 7 j2)) (inner2 (loghead 3 k2))
       (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 end)))
   (implies (and (ts-awalk-active-p pc age head col inner ell pos limit)
                 (ts-awalk-active-p other age2 head2 col2 inner2 ell pos limit)
                 (equal (ts-awalk-remaining pc age head col inner pos) (ts-awalk-remaining other age2 head2 col2 inner2 pos)))
       (equal (ts-aslot-digits pc age head col inner) (ts-aslot-digits other age2 head2 col2 inner2))))
 :rule-classes nil))

(local (defthmd ts-aslot-restore-fields
 (implies (ts-awalk-active-p pc age head col inner ell pos limit)
    (and (equal (+ 40 (loghead 2 (- pc 40))) pc)
         (equal (loghead 3 age) age) (equal (loghead 3 head) head) (equal (loghead 7 col) col) (equal (loghead 3 inner) inner)
         (equal (loghead 3 ell) ell) (equal (loghead 7 pos) pos) (equal (loghead 7 limit) limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-active-p ts-rwalk-domain member-equal acl2::loghead-identity
     (:e car) (:e cdr) (:e consp) (:e loghead) (:e binary-+) (:e unary--) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-aslot-unique-rank
 (implies (and (ts-awalk-active-p pc age head col inner ell pos limit)
               (ts-awalk-active-p other age2 head2 col2 inner2 ell pos limit)
               (equal (ts-awalk-remaining pc age head col inner pos) (ts-awalk-remaining other age2 head2 col2 inner2 pos)))
       (equal (ts-aslot-digits pc age head col inner) (ts-aslot-digits other age2 head2 col2 inner2)))
 :rule-classes nil
 :hints (("Goal" :use (ts-aslot-restore-fields (:instance ts-aslot-restore-fields (pc other) (age age2) (head head2) (col col2) (inner inner2))
      (:instance ts-aslot-unique-rank-bits (pc1 (- pc 40)) (pc2 (- other 40)) (a1 age) (a2 age2) (h1 head) (h2 head2)
         (j1 col) (j2 col2) (k1 inner) (k2 inner2) (l ell) (p pos) (end limit)))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defun ts-aslot-offset (pc age head col inner pos)
 (- (ts-awalk-span pos) (ts-awalk-remaining pc age head col inner pos)))
(local (fgl::def-fgl-thm ts-aslot-range-bits
 (let* ((pc (+ 40 (loghead 2 pc1))) (age (loghead 3 a1)) (head (loghead 3 h1)) (col (loghead 7 j1)) (inner (loghead 3 k1))
        (ell (loghead 3 l)) (pos (loghead 7 p)) (limit (loghead 7 end)) (idx (ts-aslot-offset pc age head col inner pos)))
  (implies (ts-awalk-active-p pc age head col inner ell pos limit)
   (and (natp idx) (< idx (ts-awalk-span pos)) (<= idx (ts-awalk-span pos))
        (equal (- (ts-awalk-span pos) idx) (ts-awalk-remaining pc age head col inner pos)))))
 :rule-classes nil))
(local (defthmd ts-aslot-range
 (let ((idx (ts-aslot-offset pc age head col inner pos)))
  (implies (ts-awalk-active-p pc age head col inner ell pos limit)
   (and (natp idx) (< idx (ts-awalk-span pos)) (<= idx (ts-awalk-span pos))
        (equal (- (ts-awalk-span pos) idx) (ts-awalk-remaining pc age head col inner pos)))))
 :hints (("Goal" :use (ts-aslot-restore-fields (:instance ts-aslot-range-bits (pc1 (- pc 40)) (a1 age) (h1 head) (j1 col) (k1 inner) (l ell) (p pos) (end limit)))
          :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthm ts-aslot-digits-congruence
 (implies (equal (ts-aslot-digits pc age head col inner) (ts-aslot-digits other age2 head2 col2 inner2))
   (equal (ts-awalk-point pc age head col inner ell pos limit) (ts-awalk-point other age2 head2 col2 inner2 ell pos limit)))
 :rule-classes nil :hints (("Goal" :in-theory (enable ts-aslot-digits ts-awalk-point)))))
(local (defthmd ts-aslot-position-field
 (equal (nth 8 (ts-awalk-point pc age head col inner ell pos limit)) pos)
 :hints (("Goal" :in-theory (union-theories '(ts-awalk-point nth car-cons cdr-cons (:e zp) (:e binary-+)) (theory 'minimal-theory))))))
(local (defthm ts-aslot-decode
 (implies (and (ts-awalk-running-p s ell pos limit) (ts-awalk-active-p pc age head col inner ell pos limit)
        (equal (ts-awalk-left s) (ts-awalk-remaining pc age head col inner pos)))
  (equal s (ts-awalk-point pc age head col inner ell pos limit)))
 :rule-classes nil
 :hints (("Goal" :use ((:instance ts-aslot-unique-rank (other (nth 2 s)) (age2 (nth 3 s)) (head2 (nth 4 s)) (col2 (nth 5 s)) (inner2 (nth 6 s)))
    (:instance ts-aslot-digits-congruence (other (nth 2 s)) (age2 (nth 3 s)) (head2 (nth 4 s)) (col2 (nth 5 s)) (inner2 (nth 6 s)))
    (:instance ts-aslot-position-field (pc (nth 2 s)) (age (nth 3 s)) (head (nth 4 s)) (col (nth 5 s)) (inner (nth 6 s))))
   :in-theory (union-theories '(ts-awalk-running-p ts-awalk-left) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-aslot-entry-p (ell pos limit pins prior)
 (and (ts-rwalk-domain ell pos limit)
      (ts-resreg-state-p (ts-awalk-point 40 0 0 0 0 ell pos limit) (nth 0 pins) prior)
      (ts-nc-live-window-p (ts-awalk-span pos) pins prior)))
(local (defthmd ts-aslot-entry-facts
 (let ((s (ts-awalk-point 40 0 0 0 0 ell pos limit)))
  (implies (ts-rwalk-domain ell pos limit) (and (ts-awalk-running-p s ell pos limit) (equal (ts-awalk-left s) (ts-awalk-span pos)) (natp (ts-awalk-span pos)))))
 :hints (("Goal" :in-theory (enable ts-awalk-point ts-awalk-running-p ts-awalk-active-p ts-awalk-left ts-awalk-remaining ts-awalk-span
   ts-rwalk-domain unsigned-byte-p integer-range-p)))))
(defthmd ts-aslot-each-score-component-and-clear-has-a-unique-clock-in-the-live-pin-history
 (let* ((i (ts-aslot-offset pc age head col inner pos)) (env (ts-mp-env-at i pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-awalk-active-p pc age head col inner ell pos limit))
   (and (ts-resreg-state-p (ts-awalk-point pc age head col inner ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
        (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) env) 0))))
 :hints (("Goal" :use (ts-aslot-entry-facts ts-aslot-range
   (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (ts-awalk-span pos)) (i (ts-aslot-offset pc age head col inner pos)))
   (:instance ts-awalk-every-live-clock-follows-the-head-position-and-component-loops
      (start (ts-awalk-point 40 0 0 0 0 ell pos limit)) (n (ts-aslot-offset pc age head col inner pos)))
   (:instance ts-aslot-decode (s (ts-awalk-at (ts-aslot-offset pc age head col inner pos) (ts-awalk-point 40 0 0 0 0 ell pos limit)))))
   :in-theory (union-theories '(ts-aslot-entry-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-aslot-dot-p (head col inner ell pos limit)
 (and (ts-rwalk-domain ell pos limit) (unsigned-byte-p 3 head) (unsigned-byte-p 7 col) (<= col pos) (unsigned-byte-p 3 inner)))
(defun ts-aslot-start (head col inner pos)
 (ts-aslot-offset 43 0 head col inner pos))
(local (defthmd ts-aslot-dot-age
 (implies (and (ts-aslot-dot-p head col inner ell pos limit) (unsigned-byte-p 3 age))
  (and (ts-awalk-active-p 43 age head col inner ell pos limit)
       (equal (ts-aslot-offset 43 age head col inner pos) (+ (ts-aslot-start head col inner pos) age))
       (natp age) (natp (ts-aslot-start head col inner pos))))
 :hints (("Goal" :use ((:instance ts-aslot-range (pc 43) (age 0)))
    :in-theory (e/d (ts-aslot-dot-p ts-awalk-active-p ts-aslot-start ts-aslot-offset ts-awalk-remaining ts-awalk-span unsigned-byte-p integer-range-p)
                     (ts-rwalk-domain)) :do-not-induct t))))
(local (defthmd ts-aslot-pin-in-suffix
 (implies (and (natp k) (natp n)) (equal (nth n (nthcdr k pins)) (nth (+ k n) pins)))
 :hints (("Goal" :in-theory (enable acl2::nth-of-nthcdr)))))
(local (defthmd ts-aslot-window-step
 (let* ((k (ts-aslot-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)) (env (ts-mp-env-at age ps st)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit) (unsigned-byte-p 3 age))
   (and (ts-resreg-state-p (ts-awalk-point 43 age head col inner ell pos limit) (nth age ps) (ts-mp-state-at age ps st))
        (ts-qn-bits-p (nth age ps)) (equal (svex-eval (ts-control-cancel-form) env) 0))))
 :hints (("Goal" :use (ts-aslot-dot-age (:instance ts-aslot-each-score-component-and-clear-has-a-unique-clock-in-the-live-pin-history (pc 43)))
    :in-theory (union-theories '(ts-aslot-pin-in-suffix ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       ts-ft-shifting-the-input-to-any-clock-preserves-its-observations) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-aslot-exact-pins
 (let ((env (ts-qn-env pin prior)))
 (implies (and (ts-resreg-state-p (ts-awalk-point 43 age head col inner ell pos limit) pin prior)
               (ts-aslot-dot-p head col inner ell pos limit) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-factor-clock-p 43 age env)
        (implies (bitp age) (and (ts-krd-clock-p nil age head col inner ell env) (ts-ard-clock-p :query 43 age head col inner env)
                                 (ts-ard-clock-p :score 43 age head col inner env)))
        (implies (equal age 7) (ts-aw-addr-p 43 head col inner env)))))
 :hints (("Goal" :in-theory (union-theories '(ts-resreg-state-p ts-awalk-point ts-body-state ts-aslot-dot-p ts-rwalk-domain
     ts-factor-clock-p ts-krd-clock-p ts-gain-row ts-ard-clock-p ts-ard-coordinates-p ts-aw-addr-p ts-aw-coord-p acl2::cons-equal car-cons cdr-cons (:e consp)
     (:e ts-krd-pc) (:e ts-ard-pcs) (:e ts-ard-grid-p) (:e ts-ard-component-p) (:e ts-aw-slot) (:e ts-aw-site)
     (:e member-equal) (:e equal) (:e booleanp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-aslot-clock-p (age head col inner ell pin env)
 (and (ts-qn-bits-p pin) (ts-factor-clock-p 43 age env)
      (implies (bitp age) (and (ts-krd-clock-p nil age head col inner ell env)
              (ts-ard-clock-p :query 43 age head col inner env) (ts-ard-clock-p :score 43 age head col inner env)))
      (implies (equal age 7) (ts-aw-addr-p 43 head col inner env))))
(local (defthmd ts-aslot-window-clock
 (let* ((k (ts-aslot-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit) (unsigned-byte-p 3 age))
   (ts-aslot-clock-p age head col inner ell (nth age ps) (ts-mp-env-at age ps st))))
 :hints (("Goal" :use (ts-aslot-window-step (:instance ts-aslot-exact-pins (pin (nth age (nthcdr (ts-aslot-start head col inner pos) pins)))
              (prior (ts-mp-state-at age (nthcdr (ts-aslot-start head col inner pos) pins) (ts-mp-state-at (ts-aslot-start head col inner pos) pins prior)))))
   :in-theory (union-theories '(ts-aslot-clock-p ts-mp-env-at) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-aslot-binary-words-p (head col inner ell prior)
 (and (unsigned-byte-p 40 (ts-adp-original nil nil head col inner prior))
      (unsigned-byte-p 40 (ts-adp-original nil t head col inner prior))
      (unsigned-byte-p 16 (ts-kbus-original nil head col inner ell prior))))
(local (defthmd ts-aslot-initial-clocks
 (and (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
      (equal (ts-mp-env-at 1 pins prior) (ts-factor-rising-env (nth 0 pins) (nth 1 pins) prior))
      (equal (ts-mp-env-at 2 pins prior) (ts-qn-env (nth 2 pins) (ts-adp-before-issue (nth 0 pins) (nth 1 pins) prior))))
 :hints (("Goal" :expand ((ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-adp-before-issue ts-factor-rising-env ts-mp-env-at (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-aslot-ready-instruction
 (implies (and (ts-aslot-binary-words-p head col inner ell prior)
               (ts-aslot-clock-p 0 head col inner ell (nth 0 pins) (ts-mp-env-at 0 pins prior))
               (ts-aslot-clock-p 1 head col inner ell (nth 1 pins) (ts-mp-env-at 1 pins prior))
               (ts-aslot-clock-p 2 head col inner ell (nth 2 pins) (ts-mp-env-at 2 pins prior))
               (ts-aslot-clock-p 3 head col inner ell (nth 3 pins) (ts-mp-env-at 3 pins prior))
               (ts-aslot-clock-p 4 head col inner ell (nth 4 pins) (ts-mp-env-at 4 pins prior))
               (ts-aslot-clock-p 5 head col inner ell (nth 5 pins) (ts-mp-env-at 5 pins prior))
               (ts-aslot-clock-p 6 head col inner ell (nth 6 pins) (ts-mp-env-at 6 pins prior))
               (ts-aslot-clock-p 7 head col inner ell (nth 7 pins) (ts-mp-env-at 7 pins prior)))
    (ts-awr-dot-store-p nil head col inner ell pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-aslot-binary-words-p ts-aslot-clock-p ts-aslot-initial-clocks
      ts-awr-dot-store-p ts-asum-window-p ts-adp-product-p ts-adp-read-p ts-kbus-read-p ts-ard-read-p
      (:e ts-adp-width) (:e ts-krd-pc) (:e ts-adp-site) (:e booleanp) (:e bitp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-aslot-the-eight-clocks-for-an-arbitrary-score-component-establish-its-complete-physical-write-window
 (let* ((k (ts-aslot-start head col inner pos)) (ps (nthcdr k pins)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit)
                (ts-aslot-binary-words-p head col inner ell st))
    (ts-awr-dot-store-p nil head col inner ell ps st)))
 :hints (("Goal" :use ( (:instance ts-aslot-window-clock (age 0))
             (:instance ts-aslot-window-clock (age 1))
             (:instance ts-aslot-window-clock (age 2))
             (:instance ts-aslot-window-clock (age 3))
             (:instance ts-aslot-window-clock (age 4))
             (:instance ts-aslot-window-clock (age 5))
             (:instance ts-aslot-window-clock (age 6))
             (:instance ts-aslot-window-clock (age 7))
      (:instance ts-aslot-ready-instruction (pins (nthcdr (ts-aslot-start head col inner pos) pins))
             (prior (ts-mp-state-at (ts-aslot-start head col inner pos) pins prior))))
   :in-theory (union-theories '((:e unsigned-byte-p)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-aslot-every-score-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows
 (let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at k pins prior)))
  (implies (and (ts-aslot-entry-p ell pos limit pins prior) (ts-aslot-dot-p head col inner ell pos limit)
                (ts-aslot-binary-words-p head col inner ell st) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ k 8) pins prior))
      (if (equal probe (ts-awr-destination nil head col inner))
        (loghead 40 (ts-asum-value nil head col inner ell st))
        (ts-ard-word :score probe st)))))
 :hints (("Goal" :use (ts-aslot-the-eight-clocks-for-an-arbitrary-score-component-establish-its-complete-physical-write-window
   (:instance ts-aslot-dot-age (age 0))
   (:instance ts-awr-all-eight-attention-clocks-write-only-the-selected-row-and-retain-all-other-destination-words-from-entry
      (v nil) (pins (nthcdr (ts-aslot-start head col inner pos) pins)) (prior (ts-mp-state-at (ts-aslot-start head col inner pos) pins prior))))
  :in-theory (union-theories '(ts-awr-row-p (:e ts-ard-wide) ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
        (:e natp) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-aslot-the-traversal-entry-follows-from-the-original-trained-tape
 (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior))
  (ts-aslot-entry-p 0 pos limit (nthcdr 109976 pins) (ts-mp-state-at 109976 pins prior)))
 :hints (("Goal" :use ((:instance ts-kwalk-the-original-tape-fills-the-first-layer-cache-and-reaches-attention-after-109976-clocks
       (v nil) (b 0) (p 0) (probe 0) (ram nil))
    (:instance ts-aslot-entry-facts (ell 0))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109976) (n (ts-awalk-span pos))))
   :in-theory (union-theories '(ts-aslot-entry-p ts-kwalk-tape-entry-p ts-rwalk-domain ts-awalk-point ts-aslot-pin-in-suffix
      (:e unsigned-byte-p) (:e bitp) (:e booleanp) (:e natp) (:e <) (:e equal) (:e binary-+)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-aslot-the-trained-tape-determines-each-score-update-from-the-three-words-at-its-instruction-entry
 (let* ((k (ts-aslot-start head col inner pos)) (st (ts-mp-state-at (+ 109976 k) pins prior)))
  (implies (and (ts-kwalk-tape-entry-p pos limit pins prior tape) (ts-nc-live-window-p (+ 109976 (ts-awalk-span pos)) pins prior)
                (ts-aslot-dot-p head col inner 0 pos limit) (ts-aslot-binary-words-p head col inner 0 st) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at (+ 109976 (+ k 8)) pins prior))
      (if (equal probe (ts-awr-destination nil head col inner))
        (loghead 40 (ts-asum-value nil head col inner 0 st)) (ts-ard-word :score probe st)))))
 :hints (("Goal" :use (ts-aslot-the-traversal-entry-follows-from-the-original-trained-tape (:instance ts-aslot-dot-age (ell 0) (age 0))
    (:instance ts-aslot-every-score-mac-writes-the-signed-update-at-its-exact-clock-and-preserves-all-other-rows
      (ell 0) (pins (nthcdr 109976 pins)) (prior (ts-mp-state-at 109976 pins prior))))
    :in-theory (union-theories '(ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state natp (:e natp)
       (:e unsigned-byte-p) (:e binary-+) (:e integerp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
