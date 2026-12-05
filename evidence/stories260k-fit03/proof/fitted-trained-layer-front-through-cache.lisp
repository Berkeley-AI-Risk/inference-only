; Bind the mapped cache copy to the executable reference layer.
(in-package "SV")
(include-book "fitted-trained-layer-front-through-rotation" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-lcache-origin-p (ell pos limit pins prior ram tape)
 (and (ts-lfront-to-rotation-p ell pos limit pins prior ram tape)
      (ts-nc-live-window-p 109456 pins prior)))

(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lcache-copy-entry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (ts-kwalk-entry-p ell pos limit (nthcdr 108944 pins) (ts-mp-state-at 108944 pins prior)))
 :hints (("Goal" :use (ts-lcache-geometry
    (:instance ts-lfront-the-108944-layer-clocks-deliver-the-trained-value-vector-and-residual-at-cache-entry (probe 0))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 108944) (n 512)))
   :in-theory (union-theories '(ts-lcache-origin-p ts-kwalk-entry-p ts-kwalk-coordinate ts-rwalk-point acl2::nth-of-nthcdr
      (:e ts-kwalk-site) (:e ts-kwalk-row) (:e ts-kwalk-age) (:e nfix) (:e natp) (:e binary-+) (:e unsigned-byte-p))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-lcache-model-word (bank row ell pos ram tape)
  (loghead 40 (ts-rmodel-read bank row (ts-fj-layer-state 15 ell pos ram tape) tape)))

(local (defthmd ts-lcache-model-at-start
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (member-equal bank '(:k :v)) (unsigned-byte-p 5 row))
  (equal (ts-fr-word bank row (ts-mp-state-at 108944 pins prior))
         (ts-lcache-model-word bank row ell pos ram tape)))
 :hints (("Goal" :use ((:instance ts-lfront-the-108944-layer-clocks-deliver-the-trained-value-vector-and-residual-at-cache-entry (probe row))
    (:instance ts-lfront-the-108944-layer-clocks-deliver-the-trained-rotated-query-and-key-vectors (bank :k) (probe row)))
  :in-theory (union-theories '(ts-lcache-origin-p ts-lcache-model-word ts-rbind-lane-p unsigned-byte-p integer-range-p
      member-equal acl2::car-cons acl2::cdr-cons (:e consp) (:e car) (:e cdr) (:e ts-qjoin-rows) (:e expt) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-lcache-copy-row-bits
 (let* ((j (loghead 6 i)) (r (ts-kwalk-copy-row j)) (bank (ts-kcopy-bank (ts-kwalk-copy-pc j))))
   (and (unsigned-byte-p 5 r) (member-equal bank '(:k :v)))) :rule-classes nil))
(local (defthmd ts-lcache-copy-row
 (implies (unsigned-byte-p 6 j)
  (and (unsigned-byte-p 5 (ts-kwalk-copy-row j)) (member-equal (ts-kcopy-bank (ts-kwalk-copy-pc j)) '(:k :v))))
 :hints (("Goal" :use ((:instance ts-lcache-copy-row-bits (i j))) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-lcache-model-word-width
 (unsigned-byte-p 40 (ts-lcache-model-word bank row ell pos ram tape))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-model-word bitops::unsigned-byte-p-of-loghead (:e nfix) (:e <) (:e integerp) (:e unsigned-byte-p) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-lcache-slot-binary
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 6 j))
   (unsigned-byte-p 40 (ts-kwalk-source j (ts-mp-state-at 108944 pins prior))))
 :hints (("Goal" :use (ts-lcache-copy-row
      (:instance ts-lcache-model-at-start (bank (ts-kcopy-bank (ts-kwalk-copy-pc j))) (row (ts-kwalk-copy-row j)))
      (:instance ts-lcache-model-word-width (bank (ts-kcopy-bank (ts-kwalk-copy-pc j))) (row (ts-kwalk-copy-row j))))
  :in-theory (union-theories '(ts-kwalk-source) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-lcache-count (n) (if (zp n) 0 (1+ (ts-lcache-count (1- n))))))
(local (defthmd ts-lcache-copy-previous
 (implies (and (posp n) (<= n 64)) (and (unsigned-byte-p 6 (1- n)) (natp (1- n)) (<= (1- n) 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-lcache-binary-copy-sources
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (natp n) (<= n 64))
    (ts-kwalk-binary-sources-p n (ts-mp-state-at 108944 pins prior)))
 :hints (("Goal" :induct (ts-lcache-count n)
   :in-theory (union-theories '((:induction ts-lcache-count) ts-kwalk-binary-sources-p natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-lcache-copy-previous (:instance ts-lcache-slot-binary (j (1- n))))
   :in-theory (union-theories '(ts-kwalk-binary-sources-p natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lcache-cache-address-row-width
 (unsigned-byte-p 5 (loghead 5 probe))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defthmd ts-lcache-the-layer-copy-writes-the-current-trained-cache-page-and-holds-every-other-cache-bit
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
   (equal (ts-kcell-bit v b p probe (ts-mp-state-at 109456 pins prior))
    (if (ts-kwalk-page-p b probe ell pos)
        (4vec-part-select p 1 (ts-lcache-model-word (if v :v :k) (loghead 5 probe) ell pos ram tape))
        (ts-kcell-bit v b p probe (ts-mp-state-at 108944 pins prior)))))
 :hints (("Goal" :use (ts-lcache-copy-entry
     (:instance ts-lcache-binary-copy-sources (n 64))
     (:instance ts-lcache-model-at-start (bank (if v :v :k)) (row (loghead 5 probe)))
     (:instance ts-kwalk-the-512-clocks-copy-all-original-key-and-value-rows-and-preserve-every-other-cache-bit
         (pins (nthcdr 108944 pins)) (prior (ts-mp-state-at 108944 pins prior))))
  :in-theory (union-theories '(ts-lcache-cache-address-row-width ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e natp) (:e binary-+) (:e <) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
 (let ((out (ts-mp-state-at 109456 pins prior)) (model (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
   (and (ts-ref-x-ram-agrees-p out model tape)
        (ts-resreg-state-p (list 1 0 40 0 0 0 0 ell pos limit) (nth 109456 pins) out))))
 :hints (("Goal" :use (ts-lcache-copy-entry ts-lcache-geometry
     (:instance ts-lfront-the-108944-layer-clocks-deliver-the-trained-value-vector-and-residual-at-cache-entry (probe 0))
     (:instance ts-kwalk-the-512-cache-copy-clocks-reach-the-first-attention-instruction
        (pins (nthcdr 108944 pins)) (prior (ts-mp-state-at 108944 pins prior)))
     (:instance ts-vtx-the-512-cache-copy-clocks-hold-every-residual-word
        (pins (nthcdr 108944 pins)) (prior (ts-mp-state-at 108944 pins prior))
        (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 109456 pins prior) (ts-fj-layer-state 15 ell pos ram tape) tape)))
     (:instance ts-ref-x-ram-agrees-p-necc
        (prior (ts-mp-state-at 108944 pins prior)) (ram (ts-fj-layer-state 15 ell pos ram tape))
        (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 109456 pins prior) (ts-fj-layer-state 15 ell pos ram tape) tape))))
   :in-theory (union-theories '(ts-lcache-origin-p ts-kwalk-entry-p ts-kwalk-coordinate ts-rwalk-point ts-ref-x-ram-agrees-p
      ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state acl2::nth-of-nthcdr (:e ts-kwalk-site) (:e ts-kwalk-age) (:e ts-kwalk-row)
      (:e nfix) (:e natp) (:e binary-+) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lcache-query-lane
 (implies (unsigned-byte-p 6 row) (and (ts-rbind-lane-p :q row) (unsigned-byte-p 9 row)))
 :hints (("Goal" :in-theory (enable ts-rbind-lane-p unsigned-byte-p integer-range-p)))))

(defthmd ts-lcache-the-layer-reaches-attention-with-its-trained-rotated-query-vector
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 6 row))
  (equal (ts-fr-word :q row (ts-mp-state-at 109456 pins prior)) (ts-lcache-model-word :q row ell pos ram tape)))
 :hints (("Goal" :use (ts-lcache-query-lane ts-lcache-copy-entry
    (:instance ts-lfront-the-108944-layer-clocks-deliver-the-trained-rotated-query-and-key-vectors (bank :q) (probe row))
    (:instance ts-kwalk-all-source-query-key-and-value-words-hold-through-the-cache-copy (n 512) (bank :q) (probe row)
       (pins (nthcdr 108944 pins)) (prior (ts-mp-state-at 108944 pins prior))))
   :in-theory (union-theories '(ts-lcache-origin-p ts-lcache-model-word ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      (:e natp) (:e <) (:e binary-+) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-lcache-cache-input-index-bits
 (let* ((ell (loghead 3 ell)) (col (loghead 7 col)) (pos (loghead 7 pos)) (head (loghead 3 head)) (inner (loghead 3 inner))
        (row (ts-krd-row head inner)) (addr (ts-kport-index ell col row)))
  (and (unsigned-byte-p 5 row) (unsigned-byte-p 14 addr) (equal (loghead 5 addr) row)
       (equal (ts-kwalk-page-p (ts-krd-bank ell) addr ell pos) (equal col pos)))) :rule-classes nil))
(local (defthmd ts-lcache-cache-input-index
 (let* ((row (ts-krd-row head inner)) (addr (ts-kport-index ell col row)))
 (implies (and (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (and (unsigned-byte-p 5 row) (unsigned-byte-p 14 addr) (equal (loghead 5 addr) row)
       (equal (ts-kwalk-page-p (ts-krd-bank ell) addr ell pos) (equal col pos)))))
 :hints (("Goal" :use (ts-lcache-cache-input-index-bits) :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(defthmd ts-lcache-the-layer-enters-attention-with-the-trained-key-and-value-on-its-current-page
 (let* ((row (ts-krd-row head inner)) (word (ts-lcache-model-word (if v :v :k) row ell pos ram tape)))
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (booleanp v)
    (unsigned-byte-p 7 col) (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
   (equal (ts-kbus-original v head col inner ell (ts-mp-state-at 109456 pins prior))
      (if (equal col pos) (loghead 16 word)
          (ts-kbus-original v head col inner ell (ts-mp-state-at 108944 pins prior))))))
 :hints (("Goal" :use (ts-lcache-copy-entry ts-lcache-cache-input-index
     (:instance ts-lcache-binary-copy-sources (n 64))
     (:instance ts-lcache-model-at-start (bank (if v :v :k)) (row (ts-krd-row head inner)))
     (:instance ts-lcache-model-word-width (bank (if v :v :k)) (row (ts-krd-row head inner)))
     (:instance ts-kpage-the-complete-copy-refreshes-the-current-position-and-retains-earlier-cache-words
         (pins (nthcdr 108944 pins)) (prior (ts-mp-state-at 108944 pins prior))))
   :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain
     ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state member-equal car-cons cdr-cons
       (:e consp) (:e car) (:e cdr) (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
