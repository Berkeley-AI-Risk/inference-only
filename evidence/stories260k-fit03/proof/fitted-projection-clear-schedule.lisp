; Run each projection's 64-row clear sweep before the verified matrix loop.
(in-package "SV")
(include-book "fitted-projection-matrix-schedule"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(local (defun ts-cl-count (n) (if (zp n) 0 (1+ (ts-cl-count (1- n))))))

(local (defthmd ts-cl-entire-instruction-holds-every-source-cell
 (implies (and (member-equal pc '(53 54 55 56 84 85 86 87)) (ts-wd-window-p n pc row pins prior) (booleanp high) (unsigned-byte-p 9 probe))
   (equal (ts-ac-source-word high probe (ts-mp-state-at n pins prior)) (ts-ac-source-word high probe prior)))
 :hints (("Goal" :induct (ts-cl-count n) :in-theory (union-theories '((:induction ts-cl-count)
     ts-wd-window-p ts-ow-clock-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-src-clear-accumulate-and-scale-preserve-every-original-activation-cell
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))
    :in-theory (union-theories '(ts-wd-window-p ts-ow-clock-p ts-factor-clock-p ts-mp-env-at ts-mp-state-at member-equal
        (:e unsigned-byte-p) (:e member-equal) car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-cl-model-columns-fit-the-physical-bank
 (implies (and (natp probe) (< probe (ts-pr-columns pc))) (unsigned-byte-p 9 probe))
 :hints (("Goal" :in-theory (enable ts-pr-columns unsigned-byte-p integer-range-p)))))
(local (defthmd ts-cl-a-clear-holds-an-arbitrary-source-cell
 (implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wv-clear-pc pc) row pins prior)
               (natp probe) (< probe (ts-pr-columns pc)))
  (equal (ts-ac-source-word (ts-pair-gate-p pc) probe (ts-mp-state-at 8 pins prior))
         (ts-ac-source-word (ts-pair-gate-p pc) probe prior)))
 :hints (("Goal" :use (ts-cl-model-columns-fit-the-physical-bank
     (:instance ts-cl-entire-instruction-holds-every-source-cell (n 8) (pc (ts-wv-clear-pc pc)) (high (ts-pair-gate-p pc))))
   :in-theory (union-theories '(ts-wv-clear-pc ts-pair-gate-p booleanp member-equal car-cons cdr-cons (:e car) (:e cdr)
     (:e consp) (:e equal) (:e member-equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-cl-a-complete-clear-retains-the-original-source-vector
 (implies (and (member-equal pc '(55 86)) (ts-wd-window-p 8 (ts-wv-clear-pc pc) row pins prior)
          (ts-src-input-vector-agrees-p pc prior ram tape))
   (ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape))
 :hints (("Goal" :use ((:instance ts-cl-a-clear-holds-an-arbitrary-source-cell
   (probe (ts-src-input-vector-agrees-p-witness pc (ts-mp-state-at 8 pins prior) ram tape)))
   (:instance ts-src-input-vector-agrees-p-necc (probe (ts-src-input-vector-agrees-p-witness pc (ts-mp-state-at 8 pins prior) ram tape))))
  :expand ((ts-src-input-vector-agrees-p pc (ts-mp-state-at 8 pins prior) ram tape))
  :in-theory (union-theories '(ts-pair-source-agrees-p) (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

; Advance that invariant through all columns and all output rows.
(defun ts-cl-entry (pc row ell pos limit env)
  (if (< row 64) (ts-mc-aligned-p (ts-wv-clear-pc pc) 0 row 0 ell pos limit env)
    (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit env)))
(local (defthm ts-cl-range
 (implies (and (natp row) (posp n) (<= (+ n row) 64))
  (and (unsigned-byte-p 6 row) (< row 64) (natp (1+ row)) (natp (1- n))
       (equal (+ (1- n) (1+ row)) (+ n row)) (<= (+ (1- n) (1+ row)) 64)
       (implies (not (< (1+ row) 64)) (equal row 63))))
 :rule-classes nil :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-cl-each-completed-clear-aligns-next-row-or-matrix
 (implies (and (member-equal pc '(55 86)) (unsigned-byte-p 6 row)
       (ts-mc-aligned-p (ts-wv-clear-pc pc) 8 row 0 ell pos limit env))
   (ts-cl-entry pc (1+ row) ell pos limit env))
 :hints (("Goal" :cases ((equal pc 55) (< row 63))
    :use ((:instance ts-cl-range (n 1)))
    :in-theory (union-theories '(ts-wv-clear-pc ts-wd-mac ts-mc-columns ts-cl-entry ts-mc-aligned-p ts-mc-coordinate
      integer-range-p unsigned-byte-p member-equal (:e expt) (:e member-equal) (:e binary-+) (:e unary--)
      (:e car) (:e cdr) (:e consp) car-cons cdr-cons (:e equal) (:e <)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-cl-domains
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p (ts-wv-clear-pc pc) 0 0 ell pos limit) (unsigned-byte-p 6 row))
  (and (ts-ps-site-p (ts-wv-clear-pc pc)) (ts-mc-site-p (ts-wv-clear-pc pc) row 0 ell pos limit)
       (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)))
 :hints (("Goal" :in-theory (union-theories '(ts-wv-clear-pc ts-wd-mac ts-ps-site-p ts-mc-site-p ts-mc-columns member-equal
     car-cons cdr-cons (:e unsigned-byte-p) (:e equal) (:e <) (:e car) (:e cdr) (:e consp) (:e member-equal)) (theory 'minimal-theory))))))
(local (defthmd ts-cl-start-env
 (equal (ts-mp-env-at 0 pins prior) (ts-qn-env (nth 0 pins) prior))
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-mp-env-at (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-cl-live-head
 (implies (and (posp n) (ts-ms-live n mac chunks prior))
  (and (consp chunks) (equal (len (car chunks)) 8) (ts-nc-live-window-p 8 (car chunks) prior) (ts-mc-short-defined-p mac (car chunks) prior)
       (ts-ms-live (1- n) mac (cdr chunks) (ts-mp-state-at 8 (car chunks) prior))))
 :hints (("Goal" :expand ((ts-ms-live n mac chunks prior)) :in-theory (union-theories '(posp zp) (theory 'minimal-theory))))))
(local (defthmd ts-cl-one-row-supplies-the-successor-and-preserves-the-input-vector
 (let ((clear (ts-wv-clear-pc pc)) (pins (car chunks)) (after (ts-mp-state-at 8 (car chunks) prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (posp n) (natp row) (<= (+ n row) 64) (ts-ms-live n clear chunks prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-cl-entry pc row ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
  (and (ts-ps-window-p 8 clear row pins prior) (ts-src-input-vector-agrees-p pc after ram tape)
       (ts-cl-entry pc (1+ row) ell pos limit (ts-qn-env (ts-ms-pin (cdr chunks) next) after)))))
 :hints (("Goal" :use (ts-cl-range ts-cl-domains (:instance ts-cl-live-head (mac (ts-wv-clear-pc pc)))
    (:instance ts-mc-entry-to-clear-or-clip-establishes-the-full-write-window (n 8) (pc (ts-wv-clear-pc pc)) (column 0) (pins (car chunks)))
    (:instance ts-mc-one-reached-projection-instruction-determines-all-addressed-clocks (n 8) (pc (ts-wv-clear-pc pc)) (column 0) (pins (car chunks)))
    (:instance ts-cl-a-complete-clear-retains-the-original-source-vector (pins (car chunks)))
    (:instance ts-mc-the-eight-clock-end-state-is-aligned-for-any-next-pin (pc (ts-wv-clear-pc pc)) (column 0) (pins (car chunks))
       (q (ts-ms-pin (cdr chunks) next)))
    (:instance ts-cl-each-completed-clear-aligns-next-row-or-matrix
       (env (ts-qn-env (ts-ms-pin (cdr chunks) next) (ts-mp-state-at 8 (car chunks) prior)))))
   :in-theory (union-theories '(ts-cl-entry ts-ms-pin ts-cl-start-env (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(local (defun ts-cl-induct (n row chunks prior)
 (if (zp n) (list row chunks prior)
   (ts-cl-induct (1- n) (1+ row) (cdr chunks) (ts-mp-state-at 8 (car chunks) prior)))))
(defthmd ts-cl-an-entry-to-the-clear-sweep-determines-every-output-write
 (let ((clear (ts-wv-clear-pc pc)) (after (ts-sscan-finish n chunks prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (natp n) (natp row) (<= (+ n row) 64) (ts-ms-live n clear chunks prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-cl-entry pc row ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
  (and (ts-ps-clear-rows-p n clear row chunks prior) (ts-src-input-vector-agrees-p pc after ram tape)
       (ts-cl-entry pc (+ n row) ell pos limit (ts-qn-env next after)))))
 :hints (("Goal" :induct (ts-cl-induct n row chunks prior)
    :in-theory (union-theories '((:induction ts-cl-induct) zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-cl-one-row-supplies-the-successor-and-preserves-the-input-vector ts-cl-range
         (:instance ts-cl-live-head (mac (ts-wv-clear-pc pc))))
    :expand ((:free (n row) (ts-ps-clear-rows-p n (ts-wv-clear-pc pc) row chunks prior)) (:free (n) (ts-sscan-finish n chunks prior)))
    :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :in-theory (union-theories '(ts-ps-clear-rows-p ts-sscan-finish ts-ms-pin ts-ms-live endp
        natp zp (:e zp) acl2::unicity-of-0 fix (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry
 (let ((clear (ts-wv-clear-pc pc)) (after (ts-sscan-finish 64 chunks prior)))
 (implies (and (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-ms-live 64 clear chunks prior) (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin chunks next) prior)))
  (and (ts-ps-clear-rows-p 64 clear 0 chunks prior) (ts-src-input-vector-agrees-p pc after ram tape)
       (ts-mc-site-p (ts-wd-mac pc) 0 0 ell pos limit)
       (ts-mc-aligned-p (ts-wd-mac pc) 0 0 0 ell pos limit (ts-qn-env next after)))))
 :hints (("Goal" :use ((:instance ts-cl-an-entry-to-the-clear-sweep-determines-every-output-write (n 64) (row 0))
        (:instance ts-cl-domains (row 0)))
   :in-theory (union-theories '(ts-cl-entry (:e natp) (:e unsigned-byte-p) (:e <) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-cl-both-original-output-projections-from-one-entry-before-clearing
 (let* ((clear (ts-wv-clear-pc pc)) (cleared (ts-sscan-finish 64 clears prior))
        (products (ts-wv-after 64 0 pc ell ram tape rows cleared))
        (after (ts-pr-after 64 scales products)))
 (implies (and (ts-pr-program-input-p pc ell ram tape) (member-equal pc '(55 86)) (ts-mc-site-p clear 0 0 ell pos limit)
       (ts-src-input-vector-agrees-p pc prior ram tape)
       (ts-mc-aligned-p clear 0 0 0 ell pos limit (ts-qn-env (ts-ms-pin clears (ts-ms-row-pin rows next)) prior))
       (ts-ms-live 64 clear clears prior) (ts-ms-rows-live 64 pc rows cleared)
       (ts-pr-complete-p 64 0 pc scales products))
   (and (ts-pv-output-agrees-p after (ts-pr-program-output pc ell pos ram tape) tape)
        (equal (ts-body-state (ts-qn-env next products)) (list 1 0 pc 0 0 0 0 ell pos limit))
        (ts-iter-agrees-p nil (ts-qn-env next products)) (ts-iter-agrees-p t (ts-qn-env next products)))))
 :hints (("Goal" :use (ts-ms-complete-trained-projections-from-one-matrix-entry-and-one-matching-source-vector
       (:instance ts-cl-one-clear-entry-initializes-all-rows-and-establishes-the-matrix-entry (chunks clears) (next (ts-ms-row-pin rows next)))
       (:instance ts-ms-one-matrix-entry-determines-every-mac-and-the-first-division-clock (prior (ts-sscan-finish 64 clears prior))))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
