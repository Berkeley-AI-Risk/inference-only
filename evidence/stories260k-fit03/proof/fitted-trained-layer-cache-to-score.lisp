; Supply the executable score entry from the trained projections and physical cache copy.
(in-package "SV")
(include-book "fitted-trained-layer-complete-attention" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-lcache-geometry
 (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
  (and (ts-rwalk-domain ell pos limit) (natp ell) (natp pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-lcache-origin-p ts-lfront-to-rotation-p ts-lfront-entry-p ts-midrms-domain ts-rwalk-domain
     acl2::unsigned-byte-p-forward natp (:e member-equal) (:e equal)) (theory 'minimal-theory))))))

(defun ts-lcache-reference-score-entry (ell pos ram tape)
 (acl2::tp-run-plan (take 2 (acl2::tp-attend ell pos)) (ts-fj-layer-state 15 ell pos ram tape)
                     (acl2::stories260k-fixed-rom) tape))

(defun ts-lcache-reference-after-copy (ell pos ram tape)
 (let* ((rom (acl2::stories260k-fixed-rom)) (copy (car (acl2::tp-attend ell pos))))
   (acl2::tp-run-block (acl2::tp-count copy) copy (ts-fj-layer-state 15 ell pos ram tape) rom tape)))

(local (defthmd ts-lcache-reference-head-initialization
 (let* ((rom (acl2::stories260k-fixed-rom)) (init (cadr (acl2::tp-attend ell pos)))
        (after (ts-lcache-reference-after-copy ell pos ram tape)))
  (equal (ts-lcache-reference-score-entry ell pos ram tape)
         (acl2::tp-run-block 16 init after rom tape)))
 :hints (("Goal" :in-theory (e/d (ts-lcache-reference-score-entry ts-lcache-reference-after-copy acl2::tp-attend acl2::tp-block
       acl2::tp-count acl2::tp-run-plan acl2::tp-product)
      (acl2::tp-run-block acl2::s14-reference-span-is-the-m1-block-suffix
       acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))))))

(local (defthmd ts-lcache-reference-sentinel-and-zero
 (let ((entry (ts-lcache-reference-score-entry ell pos ram tape)) (rom (acl2::stories260k-fixed-rom)))
 (implies (unsigned-byte-p 3 head)
  (and (equal (acl2::tp-read (list :max head) entry rom tape) -1099511627776)
       (equal (acl2::tp-read (list :sum head) entry rom tape) 0))))
 :hints (("Goal" :use (ts-lcache-reference-head-initialization
    (:instance acl2::s14-attention-score-blocks-leave-sum-unchanged (acl2::ell ell) (acl2::pos pos))
    (:instance acl2::s14-reference-span-is-the-m1-block-suffix
       (acl2::n 16) (acl2::block (cadr (acl2::tp-attend ell pos))) (acl2::ram (ts-lcache-reference-after-copy ell pos ram tape))
       (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
    (:instance acl2::s14-actual-score-head-initializer-writes-the-sentinel-at-each-selected-head
       (acl2::n 8) (acl2::i 0) (acl2::h head) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram (ts-lcache-reference-after-copy ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape))
    (:instance acl2::s14-attention-initialization-erases-every-old-head-sum
       (acl2::n 8) (acl2::i 0) (acl2::h head) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram (ts-lcache-reference-after-copy ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
  :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e binary-*) (:e binary-+) (:e equal) (:e <))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-lcache-the-executable-score-entry-has-initialized-maxima-and-sums
 (let ((entry (ts-lcache-reference-score-entry ell pos ram tape)))
   (and (ts-lprob-initial-reference-heads-p entry tape) (ts-latt-reference-sums-zero-p entry tape)))
 :hints (("Goal" :use (
   (:instance ts-lcache-reference-sentinel-and-zero (head (ts-lprob-initial-reference-heads-p-witness (ts-lcache-reference-score-entry ell pos ram tape) tape)))
   (:instance ts-lcache-reference-sentinel-and-zero (head (ts-latt-reference-sums-zero-p-witness (ts-lcache-reference-score-entry ell pos ram tape) tape))))
   :in-theory (union-theories '(ts-lprob-initial-reference-heads-p ts-lmax-initial-reference-p ts-latt-reference-sums-zero-p ts-rmodel-read)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-lcache-the-reference-score-state-keeps-the-rotated-query-and-residual
 (implies (member-equal bank '(:q :x))
  (equal (ts-rmodel-read bank probe (ts-lcache-reference-score-entry ell pos ram tape) tape)
         (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape)))
 :hints (("Goal" :use ((:instance acl2::s14-any-unwritten-array-survives-a-real-m1-plan
      (acl2::addr (list bank probe)) (acl2::plan (take 2 (acl2::tp-attend ell pos)))
      (acl2::ram (ts-fj-layer-state 15 ell pos ram tape)) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (e/d (ts-lcache-reference-score-entry ts-rmodel-read
        acl2::s14-plan-does-not-write-bank acl2::s14-body-does-not-write-bank acl2::tp-attend acl2::tp-block member-equal)
      (acl2::tp-read acl2::tp-run-plan acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom))) :do-not-induct t))))

(local (defthmd ts-lcache-reference-init-keeps-cache-bank
 (acl2::s14-body-does-not-write-bank (cadr (cadr (acl2::tp-attend ell pos))) (if v :vc :kc))
 :hints (("Goal" :in-theory (enable acl2::tp-attend acl2::tp-block acl2::s14-body-does-not-write-bank)))))

(local (defthmd ts-lcache-head-init-holds-cache-reads
 (equal (ts-latt-model-cache v head col inner ell (ts-lcache-reference-score-entry ell pos ram tape) tape)
        (ts-latt-model-cache v head col inner ell (ts-lcache-reference-after-copy ell pos ram tape) tape))
 :hints (("Goal" :use (ts-lcache-reference-head-initialization ts-lcache-reference-init-keeps-cache-bank
     (:instance acl2::s14-any-unwritten-array-survives-an-entire-m1-block
       (acl2::addr (list (if v :vc :kc) ell col (+ (* 8 (floor head 2)) inner))) (acl2::n 16)
       (acl2::block (cadr (acl2::tp-attend ell pos))) (acl2::ram (ts-lcache-reference-after-copy ell pos ram tape))
       (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-latt-model-cache car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal) (:e member-equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lcache-model-cache-at-score-entry
 (let ((ref-entry (ts-lcache-reference-score-entry ell pos ram tape))
       (before (ts-fj-layer-state 15 ell pos ram tape))
       (row (+ (* 8 (floor head 2)) inner)))
  (implies (and (natp ell) (natp pos) (natp row))
   (equal (ts-latt-model-cache v head col inner ell ref-entry tape)
          (if (and (equal col pos) (< row 32)) (ts-rmodel-read (if v :v :k) row before tape)
              (ts-latt-model-cache v head col inner ell before tape)))))
 :hints (("Goal" :use (ts-lcache-head-init-holds-cache-reads
     (:instance acl2::s14-complete-real-cache-copy-address-and-source
       (acl2::b (if v :vc :kc)) (acl2::q (+ (* 8 (floor head 2)) inner)) (acl2::layer ell) (acl2::time col)
       (acl2::ell ell) (acl2::pos pos) (acl2::ram (ts-fj-layer-state 15 ell pos ram tape))
       (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-lcache-reference-after-copy ts-latt-model-cache ts-rmodel-read acl2::s14-cache-bank-p
       acl2::s14-cache-source-bank (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun-sk ts-lcache-earlier-pages-agree-p (ell pos prior ram tape)
 (forall (value head col inner)
  (implies (and (booleanp value) (ts-latt-point-p head col inner pos) (< col pos))
   (let* ((before (ts-fj-layer-state 15 ell pos ram tape))
          (ref (ts-latt-model-cache value head col inner ell before tape)))
    (and (signed-byte-p 16 ref)
         (equal (ts-kbus-original value head col inner ell prior) (loghead 16 ref))))))
 :rewrite :direct)

(local (fgl::def-fgl-thm ts-lcache-head-and-cache-coordinate-bits
 (let ((head (loghead 3 h)) (inner (loghead 3 i)))
 (and (unsigned-byte-p 6 (logapp 3 inner head))
      (equal (logapp 3 inner head) (+ (* 8 head) inner))
      (unsigned-byte-p 5 (ts-krd-row head inner))
      (equal (ts-krd-row head inner) (+ (* 8 (floor head 2)) inner)))) :rule-classes nil))
(local (defthmd ts-lcache-head-and-cache-coordinate
 (implies (and (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner))
  (and (unsigned-byte-p 6 (logapp 3 inner head))
       (equal (logapp 3 inner head) (+ (* 8 head) inner))
       (unsigned-byte-p 5 (ts-krd-row head inner))
       (equal (ts-krd-row head inner) (+ (* 8 (floor head 2)) inner))))
 :hints (("Goal" :use ((:instance ts-lcache-head-and-cache-coordinate-bits (h head) (i inner)))
    :in-theory (union-theories '(acl2::loghead-identity) (theory 'minimal-theory))))))

(local (defthmd ts-lcache-origin-and-point
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col inner pos))
   (and (unsigned-byte-p 3 head) (unsigned-byte-p 3 inner) (unsigned-byte-p 7 col)
        (unsigned-byte-p 7 pos) (natp ell) (natp pos) (<= col pos)))
 :hints (("Goal" :use (ts-lcache-geometry)
  :in-theory (union-theories '(ts-latt-point-p ts-rwalk-domain) (theory 'minimal-theory))))))

(local (defthmd ts-lcache-model-rotated-query-and-cache-sources-fit
 (let ((st (ts-fj-layer-state 15 ell pos ram tape)))
 (implies (and (natp ell) (natp pos) (natp row))
  (and (implies (< row 64) (signed-byte-p 16 (ts-rmodel-read :q row st tape)))
       (implies (< row 32) (and (signed-byte-p 16 (ts-rmodel-read :k row st tape))
                              (signed-byte-p 16 (ts-rmodel-read :v row st tape)))))))
 :hints (("Goal" :use ((:instance acl2::s14-all-query-and-cache-source-ports-are-a16-after-the-real-layer-prefix
      (acl2::i row) (acl2::ell ell) (acl2::pos pos) (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
   :in-theory (union-theories '(ts-fj-layer-state ts-rmodel-read acl2::s14-m1-layer-state acl2::s14-layer-before-kv (:e natp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lcache-query-at-the-reference-score-state
 (let* ((q (ts-latt-model-query head inner (ts-lcache-reference-score-entry ell pos ram tape) tape))
        (out (ts-mp-state-at 109456 pins prior)))
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col inner pos))
   (and (signed-byte-p 16 q) (equal (ts-aframe-query head inner out) (loghead 40 q)))))
 :hints (("Goal" :use (ts-lcache-origin-and-point ts-lcache-head-and-cache-coordinate
      (:instance ts-lcache-the-layer-reaches-attention-with-its-trained-rotated-query-vector (row (logapp 3 inner head)))
      (:instance ts-lcache-model-rotated-query-and-cache-sources-fit (row (logapp 3 inner head)))
      (:instance ts-lcache-the-reference-score-state-keeps-the-rotated-query-and-residual (bank :q) (probe (logapp 3 inner head))))
   :in-theory (union-theories '(ts-latt-model-query ts-lcache-model-word ts-aframe-query unsigned-byte-p integer-range-p natp
        (:e expt) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-lcache-cache-at-the-reference-score-state
 (let* ((ref (ts-latt-model-cache v head col inner ell (ts-lcache-reference-score-entry ell pos ram tape) tape))
        (out (ts-mp-state-at 109456 pins prior)))
 (implies (and (ts-lcache-origin-p ell pos limit pins prior ram tape)
               (ts-lcache-earlier-pages-agree-p ell pos (ts-mp-state-at 108944 pins prior) ram tape)
               (ts-latt-point-p head col inner pos) (booleanp v))
    (and (signed-byte-p 16 ref) (equal (ts-kbus-original v head col inner ell out) (loghead 16 ref)))))
 :hints (("Goal" :use (ts-lcache-origin-and-point ts-lcache-head-and-cache-coordinate
      ts-lcache-the-layer-enters-attention-with-the-trained-key-and-value-on-its-current-page
      ts-lcache-model-cache-at-score-entry
      (:instance ts-lcache-earlier-pages-agree-p-necc (value v) (prior (ts-mp-state-at 108944 pins prior)))
      (:instance ts-lcache-model-rotated-query-and-cache-sources-fit (row (ts-krd-row head inner))))
    :in-theory (union-theories '(ts-lcache-model-word bitops::loghead-of-loghead-1 unsigned-byte-p integer-range-p natp
        (:e expt) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-lcache-initial-pages-p (ell pos limit pins prior ram tape)
 (and (ts-lcache-origin-p ell pos limit pins prior ram tape)
      (ts-lcache-earlier-pages-agree-p ell pos (ts-mp-state-at 108944 pins prior) ram tape)))

(defthmd ts-lcache-the-fitted-score-entry-has-the-executable-query-and-causal-key-words
 (let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
    (ts-latt-score-inputs-agree-p ell pos out entry tape)))
 :hints (("Goal" :use (
   (:instance ts-lcache-query-at-the-reference-score-state
     (head (mv-nth 0 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (col (mv-nth 1 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (inner (mv-nth 2 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape))))
   (:instance ts-lcache-cache-at-the-reference-score-state (v nil)
     (head (mv-nth 0 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (col (mv-nth 1 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (inner (mv-nth 2 (ts-latt-score-inputs-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))))
   :in-theory (union-theories '(ts-lcache-initial-pages-p ts-latt-score-inputs-agree-p (:e booleanp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lcache-the-fitted-score-entry-has-the-executable-causal-value-words
 (let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-initial-pages-p ell pos limit pins prior ram tape)
    (ts-lprob-values-agree-p ell pos out entry tape)))
 :hints (("Goal" :use (
   (:instance ts-lcache-cache-at-the-reference-score-state (v t)
     (head (mv-nth 0 (ts-lprob-values-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (col (mv-nth 1 (ts-lprob-values-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
     (inner (mv-nth 2 (ts-lprob-values-agree-p-witness ell pos (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))))
   :in-theory (union-theories '(ts-lcache-initial-pages-p ts-lprob-values-agree-p (:e booleanp)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-lcache-the-fitted-score-entry-retains-the-executable-residual
 (let ((out (ts-mp-state-at 109456 pins prior)) (entry (ts-lcache-reference-score-entry ell pos ram tape)))
  (implies (ts-lcache-origin-p ell pos limit pins prior ram tape)
    (ts-ref-x-ram-agrees-p out entry tape)))
 :hints (("Goal" :use (ts-lcache-the-layer-reaches-attention-with-its-trained-residual-and-controller
   (:instance ts-ref-x-ram-agrees-p-necc
     (prior (ts-mp-state-at 109456 pins prior)) (ram (ts-fj-layer-state 15 ell pos ram tape))
     (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape)))
   (:instance ts-lcache-the-reference-score-state-keeps-the-rotated-query-and-residual (bank :x)
     (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 109456 pins prior) (ts-lcache-reference-score-entry ell pos ram tape) tape))))
   :in-theory (union-theories '(ts-ref-x-ram-agrees-p ts-rmodel-read (:e member-equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
