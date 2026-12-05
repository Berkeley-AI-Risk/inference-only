; Cut an accepted request at the trained layer containing the next variable-operand issue.
(in-package "SV")
(include-book "fitted-trained-accepted-position-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (in-theory (disable acl2::natp-posp--1 acl2::posp-natp)))

(local (defthmd ts-lpos-one-position-clock-is-linear-in-causal-length
 (implies (natp pos)
   (equal (ts-lpos-end-clock pos) (+ 2656040 (* 12160 pos))))
 :hints (("Goal" :in-theory (enable ts-lpos-end-clock ts-lpos-fifth-normalizer-clock ts-lfront-layer-clock ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      natp)))))


(local (defthmd ts-lpos-prefix-clock-formula
 (implies (and (natp pos) (natp n))
  (equal (ts-lpos-prefix-clock pos n)
         (+ (* 2656040 n) (* 12160 pos n) (* 6080 n (1- n)))))
 :hints (("Goal" :induct (ts-lpos-prefix-clock pos n)
          :in-theory (union-theories '((:induction ts-lpos-prefix-clock) natp zp (:e equal) (:e zp))
             (theory 'minimal-theory)))
         ("Subgoal *1/2" :expand ((ts-lpos-prefix-clock pos n))
          :use (ts-lpos-one-position-clock-is-linear-in-causal-length)
          :in-theory (union-theories '(natp zp (:e zp) (:e equal) (:e <)
              (:e integerp) (:e binary-+) (:e binary-*) acl2::|arith (* x (+ y z))|
              acl2::|arith (* c (* d x))|
              acl2::|arith (+ (* c x) (* d x))| acl2::|arith (+ c (+ d x))|
              acl2::|(arith-collect-+ y x)| acl2::arith-normalize-addends
              acl2::arith-bubble-down-+-bubble-down acl2::arith-bubble-down-+-match-1)
             (theory 'minimal-theory))
          :nonlinearp t :do-not '(preprocess) :do-not-induct t)
         ("Subgoal *1/1" :expand ((ts-lpos-prefix-clock pos n))
          :in-theory (enable natp zp)))))

(local (defthmd ts-issue-the-request-entry-has-legal-start-and-limit
 (let ((limit (ts-lpos-request-limit regs)))
  (implies (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
    (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit))))
 :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-loghead
          (acl2::size1 7) (acl2::size 7) (acl2::i (1- (nth 5 regs)))))
   :in-theory (union-theories '(ts-lpos-request-entry-p ts-lpos-request-limit
      (:e nfix) (:e integerp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defun ts-issue-layer-start-clock (first ell pos)
 (+ (ts-lpos-prefix-clock first (- pos first)) 520 (* ell (ts-lfront-layer-clock pos))))

(defun ts-issue-layer-start-reference (first ell pos tape)
 (let* ((initial (ts-lpos-model-prefix first 0 nil tape))
        (position (ts-lpos-model-prefix (- pos first) first initial tape))
        (embedded (ts-qjoin-embedded pos position tape)))
   (acl2::s14-run-layer-prefix ell 0 pos embedded (acl2::stories260k-fixed-rom) tape)))

(local (defthmd ts-issue-the-start-clock-of-a-reached-layer-has-legal-natural-cuts
 (let* ((k (ts-lpos-prefix-clock cached (- pos cached))) (layer (* ell (ts-lfront-layer-clock pos))))
  (implies (and (unsigned-byte-p 7 cached) (unsigned-byte-p 7 pos) (<= cached pos)
                (unsigned-byte-p 3 ell) (< ell 5))
    (and (natp k) (natp (+ k 520)) (natp layer) (natp (+ 520 layer))
         (<= k (+ k 520 layer))
         (<= (+ k 520) (+ k 520 layer)))))
 :hints (("Goal" :use ((:instance ts-lpos-prefix-clock-formula (pos cached) (n (- pos cached))))
   :in-theory (union-theories '(ts-lfront-layer-clock ts-lfront-output-clock ts-latt-clock-span
      ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span ts-vwalk-span
      unsigned-byte-p integer-range-p natp (:e expt) (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-an-accepted-request-reaches-the-executable-layer-before-its-issue-clock
 (let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (clock (ts-issue-layer-start-clock cached ell pos)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (unsigned-byte-p 7 pos) (<= cached pos) (<= pos limit)
                (unsigned-byte-p 3 ell) (< ell 5)
                (natp n) (<= clock n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p n pins start))
   (ts-lpos-entry-p ell pos limit (nthcdr clock pins) (ts-mp-state-at clock pins start)
        (ts-issue-layer-start-reference cached ell pos tape) tape)))
 :hints (("Goal" :use (
     ts-issue-the-request-entry-has-legal-start-and-limit
     ts-issue-the-start-clock-of-a-reached-layer-has-legal-natural-cuts
     ts-issue-an-accepted-request-reaches-the-tape-entry-at-each-completed-position-prefix
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (i (+ (ts-lpos-prefix-clock cached (- pos cached)) 520)) (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (i (ts-issue-layer-start-clock cached ell pos)) (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-lpos-prefix-clock cached (- pos cached))) (n (+ 520 (* ell (ts-lfront-layer-clock pos))))
       (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
       (k (ts-lpos-prefix-clock cached (- pos cached))) (j (+ 520 (* ell (ts-lfront-layer-clock pos))))
       (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-issue-the-completed-positions-tape-entry-supplies-each-reached-layer
        (pins (nthcdr (ts-lpos-prefix-clock cached (- pos cached)) pins))
        (limit (ts-lpos-request-limit regs))
        (prior (ts-mp-state-at (ts-lpos-prefix-clock cached (- pos cached)) pins (ts-lpos-launched-state rst rx prior)))
        (ram (ts-lpos-model-prefix (- pos cached) cached (ts-lpos-model-prefix cached 0 nil tape) tape))))
   :in-theory (union-theories '(ts-issue-layer-start-clock ts-issue-layer-start-reference
      acl2::nthcdr-of-nthcdr acl2::nfix-when-natp acl2::commutativity-of-* acl2::commutativity-of-+
      acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      natp unsigned-byte-p integer-range-p (:e expt) acl2::fix fix-of-number acl2::unicity-of-0 (:e binary-+) (:e <) (:e natp) (:e nfix) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-issue-the-layer-relative-site-clock-is-natural
 (implies (and (natp row) (natp col) (unsigned-byte-p 7 pos)
               (member-equal pc '(8 48 52 65 76 82)))
   (natp (ts-issue-layer-clock-of-site pc row col pos)))
 :hints (("Goal" :in-theory (union-theories '(ts-issue-layer-clock-of-site ts-lfront-output-clock
      ts-latt-clock-span ts-lprob-layer-span ts-lprob-scale-span ts-awalk-span ts-scale-span ts-probs-span
      ts-probs-time ts-grid-rank ts-vwalk-span natp member-equal unsigned-byte-p integer-range-p
      (:e natp) (:e expt) (:e equal) (:e <)) (theory 'minimal-theory))
   :nonlinearp t :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-issue-the-clock-of-an-in-layer-site-is-the-layer-start-plus-the-offset
 (let* ((pc (nth 2 s)) (pos (nth 8 s)) (ell (nth 7 s))
        (clock (ts-issue-layer-start-clock first ell pos))
        (offset (ts-issue-layer-clock-of-site pc (nth 4 s) (nth 5 s) pos)))
   (implies (and (unsigned-byte-p 7 first) (<= first pos)
                 (ts-body-canonical-active-p s)
                 (ts-issue-variable-site-p pc (nth 3 s)) (not (equal pc 96)))
     (and (natp clock) (natp offset) (<= clock (ts-issue-coordinate-clock first s))
          (equal (ts-issue-coordinate-clock first s) (+ clock offset)))))
 :hints (("Goal" :use (
     ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
     (:instance ts-issue-the-layer-relative-site-clock-is-natural
       (pc (nth 2 s)) (pos (nth 8 s)) (row (nth 4 s)) (col (nth 5 s)))
     (:instance ts-issue-the-start-clock-of-a-reached-layer-has-legal-natural-cuts
       (cached first) (ell (nth 7 s)) (pos (nth 8 s))))
   :in-theory (union-theories '(ts-issue-variable-site-p ts-issue-site-geometry-p ts-issue-coordinate-clock
      ts-issue-layer-start-clock member-equal natp unsigned-byte-p integer-range-p
      acl2::commutativity-of-+ acl2::commutativity-2-of-+ acl2::associativity-of-+ acl2::fold-consts-in-+
      (:e expt) (:e integerp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-issue-the-accepted-live-request-supplies-the-frame-for-an-in-layer-source-clock
 (let* ((start (ts-lpos-launched-state rst rx prior))
        (s (ts-body-state (ts-mp-env-at n pins start)))
        (pc (nth 2 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s))
        (clock (ts-issue-layer-start-clock cached ell pos))
        (offset (ts-issue-layer-clock-of-site pc (nth 4 s) (nth 5 s) pos))
        (tail (nthcdr clock pins)) (layer (ts-mp-state-at clock pins start)))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (posp n) (< n (ts-lpos-request-before-scoring-clock cached (ts-lpos-request-limit regs)))
                 (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start) (ts-nc-live-window-p (1+ n) pins start)
                 (ts-issue-variable-site-p pc (nth 3 s)) (not (equal pc 96)))
     (and (ts-lpos-entry-p ell pos limit tail layer (ts-issue-layer-start-reference cached ell pos tape) tape)
          (ts-issue-site-geometry-p pc (nth 4 s) (nth 5 s) (nth 6 s) pos)
          (ts-nc-live-window-p (1+ offset) tail layer)
          (equal (ts-mp-env-at offset tail layer) (ts-mp-env-at n pins start)))))
 :hints (("Goal" :use (
     ts-issue-the-request-entry-has-legal-start-and-limit
     ts-issue-the-next-fitted-variable-operand-is-at-its-certified-clock
     (:instance ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
       (s (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
     (:instance ts-issue-the-clock-of-an-in-layer-site-is-the-layer-start-plus-the-offset
       (first cached) (s (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes
       (n (1+ n)) (i n) (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-issue-an-accepted-request-reaches-the-executable-layer-before-its-issue-clock
       (ell (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))
       (pos (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))))
     (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix
       (k (ts-issue-layer-start-clock cached
         (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
         (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))))
       (n (1+ (ts-issue-layer-clock-of-site
          (nth 2 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 4 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 5 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior)))))))
       (prior (ts-lpos-launched-state rst rx prior)))
     (:instance ts-ft-shifting-the-input-to-any-clock-preserves-its-observations
       (k (ts-issue-layer-start-clock cached
         (nth 7 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
         (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))))
       (j (ts-issue-layer-clock-of-site
          (nth 2 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 4 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 5 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))
          (nth 8 (ts-body-state (ts-mp-env-at n pins (ts-lpos-launched-state rst rx prior))))))
       (prior (ts-lpos-launched-state rst rx prior))))
   :in-theory (union-theories '(natp posp acl2::associativity-of-+ acl2::commutativity-of-+
      acl2::commutativity-2-of-+ acl2::fold-consts-in-+ (:e binary-+) (:e equal) (:e <)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
