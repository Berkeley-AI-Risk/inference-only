; Compose both output projections from their physical clear, multiply-add and scale instructions.
(in-package "SV")
(include-book "fitted-projection-dot-accumulation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-wv-clear-pc (pc) (if (equal pc 55) 53 84))
(defun ts-wv-agrees-at (done pc ell ram tape probe prior)
 (equal (ts-addr-projection-word probe prior)
        (if (< probe done) (loghead 40 (ts-pr-dot pc ell probe ram tape)) 0)))
(defun-sk ts-wv-agrees-p (done pc ell ram tape prior)
 (forall probe (implies (unsigned-byte-p 6 probe) (ts-wv-agrees-at done pc ell ram tape probe prior))))
(local (defthmd ts-wv-six-bit-coordinates
 (implies (unsigned-byte-p 6 x) (and (natp x) (not (< x 0)) (< x 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(defthmd ts-wv-clearing-the-two-banks-establishes-the-initial-matrix-invariant
 (let ((start (ts-sscan-finish 64 clears prior)))
 (implies (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
   (ts-wv-agrees-p 0 pc ell ram tape start)))
 :hints (("Goal" :use ((:instance ts-ps-both-trained-output-projections-initialize-all-sixty-four-accumulators-to-zero
         (pc (ts-wv-clear-pc pc)) (chunks clears) (probe (ts-wv-agrees-p-witness 0 pc ell ram tape (ts-sscan-finish 64 clears prior))))
    (:instance ts-wv-six-bit-coordinates (x (ts-wv-agrees-p-witness 0 pc ell ram tape (ts-sscan-finish 64 clears prior)))))
   :expand ((ts-wv-agrees-p 0 pc ell ram tape (ts-sscan-finish 64 clears prior)))
   :in-theory (union-theories '(ts-wv-clear-pc ts-wv-agrees-at (:e member-equal) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defun ts-wv-row-after (pc ell row ram tape chunks prior)
 (ts-wd-after (ts-wd-trained-pairs pc ell row ram tape) chunks prior))
(defun ts-wv-row-p (pc ell row ram tape chunks prior)
 (ts-wd-run-p (ts-wd-trained-pairs pc ell row ram tape) (ts-wd-mac pc) row chunks prior))
(local (defthmd ts-wv-row-order
 (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe))
    (and (not (< row row)) (equal (< probe (1+ row)) (or (< probe row) (equal probe row)))))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(local (defthmd ts-wv-one-trained-row-advances-any-coordinate
 (let ((after (ts-wv-row-after pc ell row ram tape chunks prior)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row) (unsigned-byte-p 6 probe)
               (ts-wv-agrees-p row pc ell ram tape prior) (ts-wv-row-p pc ell row ram tape chunks prior))
   (ts-wv-agrees-at (1+ row) pc ell ram tape probe after)))
 :hints (("Goal" :use ((:instance ts-wv-agrees-p-necc (done row)) (:instance ts-wv-agrees-p-necc (done row) (probe row))
       ts-wv-row-order ts-wd-a-complete-trained-output-row-produces-the-dot-used-by-the-divider)
   :cases ((equal probe row))
   :in-theory (union-theories '(ts-wv-row-after ts-wv-row-p ts-wv-agrees-at (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wv-each-trained-dot-advances-the-invariant-for-all-rows
 (let ((after (ts-wv-row-after pc ell row ram tape chunks prior)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (unsigned-byte-p 6 row)
               (ts-wv-agrees-p row pc ell ram tape prior) (ts-wv-row-p pc ell row ram tape chunks prior))
   (ts-wv-agrees-p (1+ row) pc ell ram tape after)))
 :hints (("Goal" :use ((:instance ts-wv-one-trained-row-advances-any-coordinate
    (probe (ts-wv-agrees-p-witness (1+ row) pc ell ram tape (ts-wv-row-after pc ell row ram tape chunks prior)))))
   :expand ((ts-wv-agrees-p (1+ row) pc ell ram tape (ts-wv-row-after pc ell row ram tape chunks prior)))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
(defun ts-wv-rows-p (n row pc ell ram tape rows prior)
 (if (zp n) (endp rows)
  (and (consp rows) (unsigned-byte-p 6 row) (ts-wv-row-p pc ell row ram tape (car rows) prior)
       (ts-wv-rows-p (1- n) (1+ row) pc ell ram tape (cdr rows)
                    (ts-wv-row-after pc ell row ram tape (car rows) prior)))))
(defun ts-wv-after (n row pc ell ram tape rows prior)
 (if (zp n) prior
     (ts-wv-after (1- n) (1+ row) pc ell ram tape (cdr rows) (ts-wv-row-after pc ell row ram tape (car rows) prior))))
(local (defthmd ts-wv-increment-row-decrement-count
 (implies (and (integerp row) (integerp n)) (equal (+ (1+ row) (1- n)) (+ row n)))))
(defthmd ts-wv-the-completed-matrix-prefix-contains-the-trained-dot-in-each-visited-row
 (implies (and (natp n) (natp row) (ts-pr-program-input-p pc ell ram tape)
             (ts-wv-rows-p n row pc ell ram tape rows prior) (ts-wv-agrees-p row pc ell ram tape prior))
   (ts-wv-agrees-p (+ row n) pc ell ram tape (ts-wv-after n row pc ell ram tape rows prior)))
 :hints (("Goal" :induct (ts-wv-rows-p n row pc ell ram tape rows prior)
   :in-theory (union-theories '((:induction ts-wv-rows-p) ts-wv-rows-p ts-wv-after zp natp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-wv-each-trained-dot-advances-the-invariant-for-all-rows (chunks (car rows))))
    :in-theory (union-theories '(ts-wv-rows-p ts-wv-after posp natp zp ts-wv-increment-row-decrement-count (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-wv-after zp natp fix acl2::commutativity-of-+ acl2::unicity-of-0 (:e zp)) (theory 'minimal-theory)))))

; At the last row, hand the exact signed accumulators to the fitted scaling sequence.
(local (fgl::def-fgl-thm ts-wv-signed-result-is-preserved
 (implies (signed-byte-p 40 value) (equal (logext 40 (loghead 40 value)) value)) :rule-classes nil))
(local (defthmd ts-wv-the-last-row-establishes-each-divider-entry
 (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-wv-agrees-p 64 pc ell ram tape prior)
               (unsigned-byte-p 6 probe))
   (ts-pr-agreement-at 0 pc ell pos ram tape probe prior))
 :hints (("Goal" :use (ts-pr-the-two-executable-projections-scale-their-trained-dots
      (:instance ts-wv-agrees-p-necc (done 64))
      (:instance ts-wv-signed-result-is-preserved (value (ts-pr-dot pc ell probe ram tape)))
      (:instance ts-wv-six-bit-coordinates (x probe)))
   :in-theory (union-theories '(ts-pr-agreement-at ts-wv-agrees-at bitops::unsigned-byte-p-of-loghead
            (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wv-all-sixty-four-trained-dots-establish-the-scaling-sweep-input
 (implies (and (ts-pr-program-input-p pc ell ram tape) (ts-wv-agrees-p 64 pc ell ram tape prior))
   (ts-pr-agrees-p 0 pc ell pos ram tape prior))
 :hints (("Goal" :use ((:instance ts-wv-the-last-row-establishes-each-divider-entry
    (probe (ts-pr-agrees-p-witness 0 pc ell pos ram tape prior))))
   :expand ((ts-pr-agrees-p 0 pc ell pos ram tape prior)) :in-theory (theory 'minimal-theory)
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-wv-both-fitted-projections-produce-the-trained-vector-from-their-issued-weight-and-activation-pairs
 (let* ((cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
  (implies (and (ts-pr-program-input-p pc ell ram tape)
                (ts-ps-clear-rows-p 64 (ts-wv-clear-pc pc) 0 clears prior)
                (ts-wv-rows-p 64 0 pc ell ram tape rows cleared)
                (ts-pr-complete-p 64 0 pc scales products))
    (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)))
 :hints (("Goal" :use
    (ts-wv-clearing-the-two-banks-establishes-the-initial-matrix-invariant
     (:instance ts-wv-the-completed-matrix-prefix-contains-the-trained-dot-in-each-visited-row
          (n 64) (row 0) (prior (ts-sscan-finish 64 clears prior)))
     (:instance ts-wv-all-sixty-four-trained-dots-establish-the-scaling-sweep-input
          (prior (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior))))
     (:instance ts-pr-both-complete-scaling-sweeps-establish-the-trained-vector-for-the-residual
          (records scales) (prior (ts-wv-after 64 0 pc ell ram tape rows (ts-sscan-finish 64 clears prior)))))
    :in-theory (union-theories '((:e natp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
