; Recover arithmetic operands through the reached attention normalization and score clocks.
(in-package "SV")
(include-book "fitted-trained-variable-issue-clock-binding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-issue-first-attention-square-sum-is-defined-at-the-reached-root
 (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape) (ts-nc-live-window-p 656 pins prior))
    (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 656 pins prior))))
 :hints (("Goal" :use ((:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 2)))
   :in-theory (union-theories '(ts-lpos-entry-p ts-sumlatch-run-p (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-a-reached-attention-normalization-row-has-its-original-divisor
 (let ((i (+ 674 (* 152 row))))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape) (natp row) (< row 64)
                (ts-nc-live-window-p (1+ i) pins prior))
    (and (ts-div-source-ready-p (ts-mp-env-at i pins prior))
         (ts-exp-source-ready-p (ts-mp-env-at i pins prior)))))
 :hints (("Goal" :use (ts-issue-first-attention-square-sum-is-defined-at-the-reached-root
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 675 (* 152 row))) (i 656))
      (:instance ts-issue-the-fitted-rms-gain-reads-its-source-operands-from-a-reached-root (pc 2) (n row) (i 18)))
   :in-theory (union-theories '(ts-lpos-entry-p natp acl2::fold-consts-in-+ acl2::commutativity-of-+
          acl2::commutativity-2-of-+ acl2::associativity-of-+ (:e binary-+) (:e <) (:e natp) (:e equal))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-completed-positions-tape-entry-supplies-each-reached-layer
 (let* ((clock (* ell (ts-lfront-layer-clock pos)))
        (embedded (ts-qjoin-embedded pos ram tape))
        (logical (acl2::s14-run-layer-prefix ell 0 pos embedded (acl2::stories260k-fixed-rom) tape)))
  (implies (and (natp ell) (< ell 5) (natp clock) (ts-lpos-tape-p pos limit pins prior ram tape)
                (ts-nc-live-window-p (+ 520 clock) pins prior))
    (ts-lpos-entry-p ell pos limit (nthcdr (+ 520 clock) pins)
                    (ts-mp-state-at (+ 520 clock) pins prior) logical tape)))
 :hints (("Goal" :use (
      ts-lpos-the-token-intake-delivers-the-executable-embedding-and-retains-the-computed-cache
      (:instance ts-lpos-each-layer-prefix-agrees-on-its-executable-activation-and-cache
       (n ell) (ell 0) (pins (nthcdr 520 pins)) (prior (ts-mp-state-at 520 pins prior))
       (ram (ts-qjoin-embedded pos ram tape)))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k 520) (n (* ell (ts-lfront-layer-clock pos))))
      (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (k 520) (j (* ell (ts-lfront-layer-clock pos)))))
   :in-theory (union-theories '(natp acl2::nthcdr-of-nthcdr acl2::nfix-when-natp
       acl2::commutativity-of-+ acl2::commutativity-of-* acl2::unicity-of-0 fix-of-number (:e equal) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lpos-entry-domains
 (implies (ts-lpos-entry-p ell pos limit pins prior ram tape)
    (and (unsigned-byte-p 3 ell) (< ell 5) (natp ell) (unsigned-byte-p 7 pos) (natp pos)
         (unsigned-byte-p 7 limit) (<= pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-lpos-entry-p ts-midrms-domain acl2::unsigned-byte-p-forward natp
    (:e member-equal)) (theory 'minimal-theory))))))

(defthmd ts-issue-the-first-109456-layer-clocks-establish-the-score-entry
 (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-nc-live-window-p 109456 pins prior))
   (ts-lcache-initial-pages-p ell pos limit pins prior ram tape))
 :hints (("Goal" :use (
    ts-lpos-entry-domains
    ts-kframe-the-computed-cache-prefix-supplies-all-earlier-pages-of-the-next-layer
    ts-kframe-the-executable-earlier-pages-at-layer-entry-suffice-for-the-trained-cache-copy
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109456) (i 94352))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109456) (i 108944))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 109456) (i 109456)))
   :in-theory (union-theories '(ts-lpos-entry-p ts-lcache-initial-pages-p
        ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p (:e natp) (:e <) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-the-attention-score-and-scale-prefix-has-its-executable-entry
 (let ((out (ts-mp-state-at 109456 pins prior))
       (tail (nthcdr 109456 pins))
       (entry (ts-lcache-reference-score-entry ell pos ram tape)))
   (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                 (ts-nc-live-window-p (+ 109456 (ts-lprob-scale-span pos)) pins prior))
     (and (ts-lscale-origin-p ell pos limit tail out entry tape)
          (ts-lprob-initial-reference-heads-p entry tape))))
 :hints (("Goal" :use (
     ts-lpos-entry-domains
     ts-issue-the-first-109456-layer-clocks-establish-the-score-entry
     ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
     ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
     ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n (+ 109456 (ts-lprob-scale-span pos))) (i 109456))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 109456) (n (ts-lprob-scale-span pos)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
        (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
        (n (ts-lprob-scale-span pos)) (i (ts-awalk-span pos))))
   :in-theory (union-theories '(ts-lcache-initial-pages-p ts-aslot-entry-p ts-lscale-origin-p ts-lprob-scale-span ts-awalk-span ts-scale-span
       ts-rwalk-domain ts-awalk-point acl2::nth-of-nthcdr (:e nfix) acl2::commutativity-of-+
       natp unsigned-byte-p integer-range-p (:e expt) (:e zp) (:e natp) (:e <) (:e equal) (:e binary-+))
      (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (fgl::def-fgl-thm ts-latt-previous-point-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)) (i (loghead 3 i)) (p (loghead 7 p)))
 (implies (and (ts-latt-point-p h j i p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p)))
 :rule-classes nil))
(local (defthmd ts-latt-previous-point
 (implies (and (ts-latt-point-p h j i p) (unsigned-byte-p 7 p) (not (ts-adot-first h j i)))
  (ts-latt-point-p (ts-adot-h h j i) (ts-adot-j j i p) (ts-adot-i i) p))
 :hints (("Goal" :use (ts-latt-previous-point-bits)
   :in-theory (union-theories '(ts-latt-point-p acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-latt-binary-query
 (unsigned-byte-p 40 (loghead 40 x))
 :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(local (fgl::def-fgl-thm ts-latt-index-bits
 (let ((h (loghead 3 h)) (j (loghead 7 j)))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :rule-classes nil))
(local (defthmd ts-latt-index
 (implies (and (unsigned-byte-p 3 h) (unsigned-byte-p 7 j))
  (and (unsigned-byte-p 10 (logapp 7 j h)) (equal (logtail 7 (logapp 7 j h)) h) (equal (loghead 7 (logapp 7 j h)) j)))
 :hints (("Goal" :use (ts-latt-index-bits)
   :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-lscale-domain
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp (ts-awalk-span pos)) (natp (ts-scale-span pos))
       (natp (+ (ts-awalk-span pos) (ts-scale-span pos)))))
 :hints (("Goal" :in-theory (e/d (ts-lscale-origin-p ts-aslot-entry-p ts-rwalk-domain ts-awalk-span ts-scale-span
        natp unsigned-byte-p integer-range-p) (ts-nc-live-window-p ts-resreg-state-p))))))

(local (defthmd ts-lscale-first-pin
 (implies (natp n) (equal (nth 0 (nthcdr n pins)) (nth n pins)))
 :hints (("Goal" :in-theory (e/d (acl2::nth-of-nthcdr natp) (nth nthcdr))))))

(local (defthmd ts-lscale-enter-scaling
 (let ((n (ts-awalk-span pos)))
 (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
   (ts-cell-loop-p ell pos limit (nthcdr n pins) (ts-mp-state-at n pins prior))))
 :hints (("Goal" :use (ts-lscale-domain
      (:instance ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer (head 0))
      (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k (ts-awalk-span pos)) (n (ts-scale-span pos))))
   :in-theory (union-theories '(ts-lscale-origin-p ts-cell-loop-p ts-scale-point ts-lscale-first-pin
      acl2::commutativity-of-+ acl2::unicity-of-0 fix-of-number (:e unsigned-byte-p) (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lscale-maximum-bits
 (unsigned-byte-p 48 (ts-ahinit-value :max))
 :hints (("Goal" :in-theory (union-theories '((:e ts-ahinit-value) (:e unsigned-byte-p)) (theory 'minimal-theory))))))
(local (defthmd ts-lscale-grid-point
 (let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
   (ts-hmax-inputs head col out)))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-maximum-bits
     ts-latt-the-fitted-score-matrix-matches-the-executable-dot-products
     ts-latt-the-score-traversal-initializes-all-head-maxima-and-sums-in-every-layer
     (:instance ts-latt-binary-query (x (acl2::s14-dot-scan
       (acl2::s14-score-terms 8 0 head col ell ram (acl2::stories260k-fixed-rom) tape) 0))))
  :in-theory (union-theories '(ts-lscale-origin-p ts-latt-point-p ts-hmax-inputs ts-aframe-score (:e unsigned-byte-p) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lscale-grid-through
 (let ((out (ts-mp-state-at (ts-awalk-span pos) pins prior)))
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
   (ts-grid-inputs-through head col pos out)))
 :hints (("Goal" :induct (ts-grid-inputs-through head col pos (ts-mp-state-at (ts-awalk-span pos) pins prior))
     :in-theory (union-theories '((:induction ts-grid-inputs-through)) (theory 'minimal-theory)))
   ("Subgoal *1/1" :use (ts-lscale-grid-point ts-lscale-domain)
    :expand ((:free (st) (ts-grid-inputs-through head col pos st)))
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/2" :use (ts-lscale-grid-point ts-lscale-domain
       (:instance ts-latt-previous-point (h head) (j col) (i 0) (p pos)))
    :expand ((:free (st) (ts-grid-inputs-through head col pos st)))
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p ts-adot-first ts-adot-h ts-adot-i ts-adot-j
       natp unsigned-byte-p integer-range-p (:e expt) (:e zp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/3" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/4" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/5" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/6" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/7" :use (ts-lscale-grid-point ts-lscale-domain)
    :in-theory (union-theories '(ts-rwalk-domain ts-latt-point-p natp unsigned-byte-p integer-range-p (:e expt)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lprob-scaled-word-width
 (unsigned-byte-p 40 (ts-scw-scaled x))
 :hints (("Goal" :in-theory (union-theories '(ts-scw-scaled bitops::unsigned-byte-p-of-loghead (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-max-fold-width
 (implies (posp n) (unsigned-byte-p 48 (ts-grid-max-fold n head prior)))
 :hints (("Goal" :expand ((ts-grid-max-fold n head prior))
    :in-theory (union-theories '(ts-hmax-word bitops::unsigned-byte-p-of-loghead posp zp (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-lprob-binary-at-each-exponential-cell
 (let* ((end (ts-lprob-scale-span pos))
        (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
   (ts-probs-inputs head col out)))
 :hints (("Goal" :use (ts-lscale-domain ts-lscale-enter-scaling
     (:instance ts-lscale-grid-through (head 7) (col pos))
     (:instance ts-latt-index (h head) (j col))
     (:instance ts-lprob-max-fold-width (n (1+ pos)) (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     (:instance ts-lprob-scaled-word-width
       (x (ts-ard-word :score (logapp 7 col head) (ts-mp-state-at (ts-awalk-span pos) pins prior))))
     (:instance ts-grid-at-exponential-entry-every-causal-score-is-scaled-and-each-head-holds-the-folded-maximum
       (probe (logapp 7 col head)) (hprobe head) (pins (nthcdr (ts-awalk-span pos) pins))
       (prior (ts-mp-state-at (ts-awalk-span pos) pins prior)))
     ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller)
   :in-theory (union-theories '(ts-lprob-scale-span ts-latt-point-p ts-cell-coordinates-p ts-rwalk-domain
      ts-probs-inputs ts-hmax-inputs ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      unsigned-byte-p integer-range-p posp (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-lprob-bounds-bits
 (let ((head (loghead 3 h)) (col (loghead 7 c)) (pos (loghead 7 p)) (ell (loghead 3 l)) (limit (loghead 7 e)))
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))) :rule-classes nil))
(local (defthmd ts-lprob-bounds
 (implies (ts-cell-coordinates-p head col ell pos limit)
  (and (natp head) (natp col) (natp pos) (< pos 128)
   (implies (not (ts-aclr-first head col)) (ts-cell-coordinates-p (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) ell pos limit))))
 :hints (("Goal" :use ((:instance ts-lprob-bounds-bits (h head) (c col) (p pos) (l ell) (e limit))) :in-theory (union-theories '(ts-cell-coordinates-p ts-rwalk-domain acl2::loghead-identity) (theory 'minimal-theory))))))
(local (defun ts-lprob-enumerate (head col pos)
 (declare (xargs :measure (+ (* 128 (nfix head)) (nfix col)) :hints (("Goal" :in-theory (enable ts-aclr-first ts-aclr-prev-head ts-aclr-prev-col natp zp nfix)))))
 (if (and (natp head) (natp col) (natp pos) (< pos 128) (not (ts-aclr-first head col)))
   (1+ (ts-lprob-enumerate (ts-aclr-prev-head head col) (ts-aclr-prev-col col pos) pos)) 0)))
(local (defthmd ts-lprob-all-inputs
 (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-cell-coordinates-p head col ell pos limit))
 (ts-probs-inputs-through head col pos (ts-mp-state-at (ts-lprob-scale-span pos) pins prior)))
 :hints (("Goal" :induct (ts-lprob-enumerate head col pos) :in-theory (union-theories '((:induction ts-lprob-enumerate)) (theory 'minimal-theory)))
 ("Subgoal *1/1" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/2" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/3" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/4" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/5" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)
 ("Subgoal *1/6" :use (ts-lprob-bounds ts-lprob-binary-at-each-exponential-cell) :expand ((:free (st) (ts-probs-inputs-through head col pos st))) :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-reached-score-and-scale-clocks-supply-the-probability-inputs
 (let* ((clock (ts-lprob-scale-span pos)) (out (ts-mp-state-at clock pins prior)) (tail (nthcdr clock pins)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape)
                (ts-cell-coordinates-p head col ell pos limit))
    (and (ts-issue-probability-start-p ell pos limit tail out)
         (ts-probs-inputs-through head col pos out))))
 :hints (("Goal" :use (ts-lprob-all-inputs ts-lscale-domain
      (:instance ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller (head 0)))
   :in-theory (union-theories '(ts-issue-probability-start-p ts-lscale-first-pin ts-lprob-scale-span
      ts-eprob-point ts-scale-point (:e unsigned-byte-p) (:e nfix) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-issue-a-reached-attention-exponential-has-its-original-score-difference
 (let* ((score-entry 109456)
        (probability-entry (+ score-entry (ts-lprob-scale-span pos)))
        (local-clock (+ 9 (ts-probs-time head col pos)))
        (clock (+ probability-entry local-clock))
        (env (ts-mp-env-at clock pins prior)))
  (implies (and (ts-lpos-entry-p ell pos limit pins prior ram tape)
                (ts-cell-coordinates-p head col ell pos limit)
                (ts-nc-live-window-p (1+ clock) pins prior))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env))))
 :hints (("Goal" :use (
     ts-lpos-entry-domains
     (:instance ts-lprob-bounds)
     ts-issue-the-attention-score-and-scale-prefix-has-its-executable-entry
     (:instance ts-issue-the-reached-score-and-scale-clocks-supply-the-probability-inputs
       (pins (nthcdr 109456 pins)) (prior (ts-mp-state-at 109456 pins prior))
       (ram (ts-lcache-reference-score-entry ell pos ram tape)))
     (:instance ts-issue-the-probability-sweep-supplies-the-original-score-difference-at-the-exponential-clock
       (pins (nthcdr (+ 109456 (ts-lprob-scale-span pos)) pins))
       (prior (ts-mp-state-at (+ 109456 (ts-lprob-scale-span pos)) pins prior)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (+ 109456 (ts-lprob-scale-span pos) 10 (ts-probs-time head col pos)))
       (i (+ 109456 (ts-lprob-scale-span pos))))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (+ 109456 (ts-lprob-scale-span pos))) (n (+ 10 (ts-probs-time head col pos))))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (k 109456) (j (ts-lprob-scale-span pos)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       (k (+ 109456 (ts-lprob-scale-span pos))) (j (+ 9 (ts-probs-time head col pos)))))
   :in-theory (union-theories '(ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-time ts-grid-rank
      natp unsigned-byte-p integer-range-p acl2::nthcdr-of-nthcdr acl2::nfix-when-natp acl2::fold-consts-in-+
      acl2::associativity-of-+ acl2::commutativity-of-+ acl2::commutativity-2-of-+
      (:e natp) (:e nfix) (:e binary-+) (:e binary-*) (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
