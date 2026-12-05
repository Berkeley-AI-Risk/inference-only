; Query, key and value projection writes over eight mapped-netlist clocks.
(in-package "SV")
(include-book "fitted-trained-query-key-value-memory-writes" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *ts-qm-sites* '(10 11 13 14 15 17 18 19 21))
(defun ts-qm-bank (pc) (cond ((member-equal pc '(10 11 13)) :q) ((member-equal pc '(14 15 17)) :k) (t :v)))
(defun ts-qm-entry-p (pc row col ell pos limit pins prior)
 (and (member-equal pc *ts-qm-sites*) (ts-matrix-site-p pc row col ell pos limit) (ts-nc-live-window-p 8 pins prior)
    (ts-matrix-aligned-p pc 0 row col ell pos limit (ts-mp-env-at 0 pins prior))))
(local (defthmd ts-qm-fields(let ((s (ts-body-state env))) (and (equal (nth 4 s) (svex-eval (ts-gain-row) env)) (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state ts-gain-row nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))


(local (defthmd ts-qm-ordinary-coordinates
 (implies (and (member-equal pc *ts-qm-sites*) (ts-matrix-site-p pc row col ell pos limit) (unsigned-byte-p 3 i))
  (and (natp i) (< i 8) (<= i 8) (unsigned-byte-p 8 pc) (unsigned-byte-p 7 i) (unsigned-byte-p 10 row)
     (equal (ts-matrix-coordinate pc i row col ell pos limit) (list 1 0 pc i row col 0 ell pos limit))))
 :hints (("Goal" :in-theory (enable ts-matrix-site-p ts-matrix-coordinate member-equal unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-qm-clock-from-fields
 (implies (and (equal (ts-body-state env) (list 1 0 pc i row col 0 ell pos limit)) (equal (svex-eval (ts-control-cancel-form) env) 0)
         (unsigned-byte-p 8 pc) (unsigned-byte-p 7 i) (unsigned-byte-p 10 row))
  (and (ts-qa-clock-p env) (equal (svex-eval (ts-launch-observe :pc) env) pc)
       (equal (svex-eval (ts-launch-observe :age) env) i) (equal (svex-eval (ts-gain-row) env) row)))
 :hints (("Goal" :use (ts-qm-fields)
   :in-theory (union-theories '(ts-qa-clock-p nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qm-clock
 (let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-qm-entry-p pc row col ell pos limit pins prior) (unsigned-byte-p 3 i))
  (and (ts-qa-clock-p env) (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-launch-observe :pc) env) pc)
       (equal (svex-eval (ts-launch-observe :age) env) i) (equal (svex-eval (ts-gain-row) env) row))))
 :hints (("Goal" :use (ts-qm-ordinary-coordinates (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 8))
      (:instance ts-matrix-one-entry-determines-all-eight-clocks (n i) (column col))
      (:instance ts-qm-clock-from-fields (env (ts-mp-env-at i pins prior))))
    :in-theory (union-theories '(ts-qm-entry-p ts-matrix-aligned-p (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-qm-destination
 (implies (and (member-equal pc *ts-qm-sites*) (member-equal bank *ts-qa-banks*) (ts-matrix-site-p pc row col ell pos limit))
   (and (iff (member-equal pc (ts-qa-writers bank)) (equal bank (ts-qm-bank pc)))
        (implies (equal bank (ts-qm-bank pc)) (equal (ts-qa-destination bank pc row) row))))
 :hints (("Goal" :in-theory (enable ts-qm-bank ts-qa-writers ts-qa-destination ts-fr-width ts-matrix-site-p ts-matrix-row-count
       unsigned-byte-p integer-range-p member-equal acl2::loghead-identity)))))

(local (defthmd ts-qm-first-prior (equal (ts-mp-state-at 0 pins prior) prior) :hints (("Goal" :in-theory (enable ts-mp-state-at)))))
(local (defthmd ts-qm-next-state
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand (ts-mp-state-at (1+ i) pins prior)
     :in-theory (e/d (natp zp) (ts-mp-state-at ts-row-state-after))))))
(local (defthmd ts-qm-before
 (equal (ts-qn-env (nth i pins) (ts-mp-state-at i pins prior)) (ts-mp-env-at i pins prior))
 :hints (("Goal" :in-theory (union-theories '(ts-mp-env-at) (theory 'minimal-theory))))))
(local (defthmd ts-qm-step
 (let ((st (ts-mp-state-at i pins prior)) (env (ts-mp-env-at i pins prior)))
 (implies (and (ts-qm-entry-p pc row col ell pos limit pins prior) (unsigned-byte-p 3 i)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at (1+ i) pins prior))
     (if (and (equal i 7) (equal bank (ts-qm-bank pc)) (equal row probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) env) 0)
          (ts-fr-word bank probe st)))))
 :hints (("Goal" :use (ts-qm-clock ts-qm-destination ts-qm-ordinary-coordinates ts-qm-next-state
      (:instance ts-qa-on-any-live-clock-only-the-addressed-query-key-or-value-row-can-take-the-forty-bit-result
       (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-qm-before ts-qm-entry-p ts-qa-write-p (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-qm-nine-projection-instructions-update-only-one-row-on-the-eighth-edge
 (implies (and (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe))
          (4vec-concat 40 (svex-eval (ts-head-score-word-form "head_score" 40) (ts-mp-env-at 7 pins prior)) 0)
          (ts-fr-word bank probe prior))))
 :hints (("Goal" :use (ts-qm-first-prior (:instance ts-qm-step (i 0))
     (:instance ts-qm-step (i 1))
     (:instance ts-qm-step (i 2))
     (:instance ts-qm-step (i 3))
     (:instance ts-qm-step (i 4))
     (:instance ts-qm-step (i 5))
     (:instance ts-qm-step (i 6))
     (:instance ts-qm-step (i 7)))
   :in-theory (union-theories '((:e binary-+) (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-qm-mac-sites
 (implies (member-equal pc '(11 15 19))
    (and (member-equal pc '(11 15 19 68 72)) (equal (ts-fr-weight-bank pc) (ts-qm-bank pc))))
 :hints (("Goal" :in-theory (enable member-equal ts-fr-weight-bank ts-qm-bank)))))
(local (fgl::def-fgl-thm ts-qm-storing-all-forty-bits
 (equal (4vec-concat 40 (loghead 40 v) 0) (loghead 40 v)) :rule-classes nil))
(defthmd ts-qm-each-query-key-and-value-mac-stores-its-trained-dot-product-step-and-preserves-all-other-cells
 (let ((acc (ts-fr-word (ts-qm-bank pc) row prior)))
 (implies (and (member-equal pc '(11 15 19)) (ts-qm-entry-p pc row col ell pos limit pins prior)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe)
       (unsigned-byte-p 40 acc) (unsigned-byte-p 16 (ts-head-activation-column-word col prior)))
  (equal (ts-fr-word bank probe (ts-mp-state-at 8 pins prior))
     (if (and (equal bank (ts-qm-bank pc)) (equal row probe))
          (loghead 40 (+ acc (ts-fw-increment pc ell row col ram tape prior))) (ts-fr-word bank probe prior)))))
 :hints (("Goal" :use (ts-qm-nine-projection-instructions-update-only-one-row-on-the-eighth-edge ts-qm-mac-sites
      (:instance ts-matrix-the-eight-clock-end-state-is-aligned-for-any-next-pin (column col) (q nil))
      (:instance ts-matrix-each-of-the-five-multiply-instructions-fetches-its-trained-coefficient-and-normalized-column (column col))
      ts-fu-the-five-matrix-instructions-send-the-trained-dot-product-step-to-the-write-bus
      (:instance ts-qm-storing-all-forty-bits (v (+ (ts-fr-word (ts-qm-bank pc) row prior) (ts-fw-increment pc ell row col ram tape prior)))))
    :in-theory (union-theories '(ts-qm-entry-p ts-fw-increment (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
