; Derive both intermediate sum operands from physical capture and the actual sum of squares of the entry activation vector.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-flat-reference" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun ts-sumlatch-hold-p (pc age)
 (or (member-equal pc '(2 5 59 62)) (and (member-equal pc '(4 61)) (member-equal age '(1 2 3 4 5 6 7)))))
(defun ts-sumlatch-ages (ages)
 (if (endp ages) 0 (svex-call 'bitor (list (m5d-vg-test '=== (ts-launch-observe :age) (car ages)) (ts-sumlatch-ages (cdr ages))))))
(defun ts-sumlatch-sum-guard ()
 (m5d-vg-all (list (svex-call 'bitor (list (ts-gm-sites '(2 5 59 62))
      (svex-call 'bitand (list (ts-gm-sites '(4 61)) (ts-sumlatch-ages '(1 2 3 4 5 6 7))))))
    (ts-head-clock-sized 48 (ts-rms-ss t nil)))))
(defun ts-sumlatch-sum-port (next)
 (ts-qd-selected (ts-sumlatch-sum-guard) (ts-rms-ss t next)))
(ts-factor-compare (ts-sumlatch-sum-port t) (ts-sumlatch-sum-port nil) ts-sumlatch-physical-sum-holds)
(local (defthmd ts-sumlatch-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-sumlatch-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-sumlatch-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-sumlatch-known-equality ts-sumlatch-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-sumlatch-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-sumlatch-age-equality
 (implies (integer-listp ages)
    (equal (svex-eval (ts-sumlatch-ages ages) env)
           (if (member-equal (svex-eval (ts-launch-observe :age) env) ages) 1 0)))
 :hints (("Goal" :induct (ts-sumlatch-ages ages) :in-theory (union-theories '(ts-sumlatch-ages integer-listp member-equal
     ts-sumlatch-known-equality ts-sumlatch-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-sumlatch-sum-guard-on
 (implies (and (ts-sumlatch-hold-p (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-launch-observe :age) env))
     (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env))) (equal (svex-eval (ts-sumlatch-sum-guard) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-sumlatch-sum-guard ts-sumlatch-hold-p ts-sumlatch-age-equality ts-sumlatch-eval-bitor (:e 4vec-bitor) ts-sumlatch-sites-equality ts-product-clock-defined-size-makes-the-test-true
    m5d-vg-all ts-sumlatch-eval-bitand ts-row-eval-of-integer (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) endp car-cons cdr-cons
    (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-sumlatch-clear-root-and-post-fetch-scale-clocks-preserve-the-sum-operand-latch
 (implies (and (ts-sumlatch-hold-p (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-launch-observe :age) env))
        (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) env)))
     (equal (svex-eval (ts-rms-ss t t) env) (svex-eval (ts-rms-ss t nil) env)))
 :hints (("Goal" :use (ts-sumlatch-physical-sum-holds ts-sumlatch-sum-guard-on
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-sumlatch-sum-guard)) (rhs (ts-rms-ss t t)))
      (:instance ts-probability-true-guard-selects-the-expression (en (ts-sumlatch-sum-guard)) (rhs (ts-rms-ss t nil))))
   :in-theory (union-theories '(ts-sumlatch-sum-port ts-qd-selected) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))


(local (defthmd ts-sumlatch-follow-sum
 (implies (ts-qn-bits-p p)
   (equal (svex-eval (ts-rms-ss t nil) (ts-factor-rising-env p q prior))
          (svex-eval (ts-rms-ss t t) (ts-qn-env p prior))))
 :hints (("Goal" :use ((:instance ts-rad-a-physical-state-word-follows-one-clock (width 48) (path '("core" . "ss_operand"))))
   :in-theory (union-theories '(ts-rms-ss (:e ts-head-weight-path-compatible-p) (:e natp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sumlatch-a-nonfetch-clock-retains-the-physical-registered-sum
 (let ((env (ts-qn-env p prior)))
  (implies (and (ts-qn-bits-p p) (ts-sumlatch-hold-p (svex-eval (ts-launch-observe :pc) env) (svex-eval (ts-launch-observe :age) env))
                (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
     (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-ff-frame-sum prior))))
 :hints (("Goal" :use ((:instance ts-sumlatch-follow-sum (q nil))
     (:instance ts-sumlatch-clear-root-and-post-fetch-scale-clocks-preserve-the-sum-operand-latch (env (ts-qn-env p prior))))
    :in-theory (union-theories '(ts-factor-rising-env ts-ff-frame-the-sum-operand-reads-only-the-starting-register)
         (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(defun ts-sumlatch-run-p (pc ell pos limit pins prior)
 (and (ts-midrms-domain pc ell pos limit) (ts-midrms-aligned-p pc 0 ell pos limit (nth 0 pins) prior)
      (ts-nc-live-window-p 656 pins prior)))
(local (defthmd ts-sumlatch-clock
 (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (natp i) (< i 656))
  (and (ts-factor-clock-p (ts-midrms-pc pc i) (ts-midrms-age i) (ts-mp-env-at i pins prior))
       (ts-qn-bits-p (nth i pins))))
 :hints (("Goal" :use ((:instance ts-midrms-one-normalization-entry-controls-all-656-square-sum-and-root-edges (n i))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656))
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i (1+ i)))
    (:instance ts-midrms-a-live-clock-advances-the-square-sum-and-root-with-both-engines-and-lookup
       (p (nth i pins)) (prior (ts-mp-state-at i pins prior)) (q nil)))
   :expand ((ts-nc-live-window-p (1+ i) pins prior))
   :in-theory (e/d (ts-sumlatch-run-p ts-mp-env-at unsigned-byte-p integer-range-p natp zp)
    (ts-midrms-domain ts-midrms-aligned-p ts-nc-live-window-p ts-mp-state-at ts-midrms-pc ts-midrms-age ts-factor-clock-p ts-qn-bits-p nth svex-eval ts-control-cancel-form ts-qn-env ts-row-state-after))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sumlatch-model-range
 (implies (and (ts-midrms-domain pc ell pos limit) (natp i) (or (< i 2) (and (<= 521 i) (< i 656))))
    (ts-sumlatch-hold-p (ts-midrms-pc pc i) (ts-midrms-age i)))
 :hints (("Goal" :in-theory (enable ts-midrms-domain ts-midrms-pc ts-midrms-age ts-sumlatch-hold-p member-equal natp)))))
(local (defthmd ts-sumlatch-next-state
 (implies (natp i) (equal (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins)) (ts-mp-state-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior)) :in-theory (e/d (natp) (ts-mp-state-at ts-row-state-after nth))))))
(local (defthmd ts-sumlatch-hold-clock
 (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (natp i) (or (< i 2) (and (<= 521 i) (< i 656)))
               (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at i pins prior))))
    (equal (ts-ff-frame-sum (ts-mp-state-at (1+ i) pins prior)) (ts-ff-frame-sum (ts-mp-state-at i pins prior))))
 :hints (("Goal" :use (ts-sumlatch-clock ts-sumlatch-model-range
     (:instance ts-sumlatch-a-nonfetch-clock-retains-the-physical-registered-sum (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-sumlatch-run-p ts-factor-clock-p ts-mp-env-at ts-sumlatch-next-state (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-sumlatch-entry-state (equal (ts-mp-state-at 0 pins prior) prior)
 :hints (("Goal" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e zp)) (theory 'minimal-theory))))))
(defthmd ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear
 (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
  (equal (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 pins prior)) (ts-ff-frame-sum prior)))
 :hints (("Goal" :use ((:instance ts-sumlatch-hold-clock (i 0)) (:instance ts-sumlatch-hold-clock (i 1)))
  :in-theory (union-theories '(ts-mp-env-at ts-sumlatch-entry-state ts-ff-frame-the-sum-operand-reads-only-the-starting-register
      (:e natp) (:e binary-+) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(local (defun ts-sumlatch-last-clocks (i) (if (or (zp i) (<= i 521)) i (ts-sumlatch-last-clocks (1- i)))))
(local (defthmd ts-sumlatch-last-range
 (implies (and (natp i) (< 521 i) (<= i 656)) (and (natp (1- i)) (<= 521 (1- i)) (< (1- i) 656) (<= (1- i) 656) (equal (1+ (1- i)) i)))))
(defthmd ts-sumlatch-the-scale-fetch-is-retained-through-the-entire-square-root
 (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (natp i) (<= 521 i) (<= i 656)
        (unsigned-byte-p 48 (ts-ff-frame-sum (ts-mp-state-at 521 pins prior))))
   (equal (ts-ff-frame-sum (ts-mp-state-at i pins prior)) (ts-ff-frame-sum (ts-mp-state-at 521 pins prior))))
 :hints (("Goal" :induct (ts-sumlatch-last-clocks i) :in-theory (union-theories '((:induction ts-sumlatch-last-clocks) natp zp) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-sumlatch-last-range (:instance ts-sumlatch-hold-clock (i (1- i))))
     :in-theory (union-theories '(natp zp (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sumlatch-sites
 (implies (ts-midrms-domain pc ell pos limit)
  (and (member-equal pc '(2 59 90)) (ts-nc-site-p pc 0 ell pos limit) (member-equal (+ 1 pc) (ts-rms-sites nil))
       (member-equal (+ 2 pc) (ts-rms-sites t)) (ts-nc-site-p (+ 1 pc) 0 ell pos limit)
       (implies (equal pc 2) (member-equal pc '(2 90)))))
 :hints (("Goal" :in-theory (enable ts-midrms-domain ts-nc-site-p member-equal ts-rms-sites)))))
(local (defthmd ts-sumlatch-first-record-pin
 (equal (ts-nc-next-pin (ts-midhist-scan-rows 64 8 pins) next) (nth 8 pins))
 :hints (("Goal" :expand ((ts-midhist-scan-rows 64 8 pins) (ts-fb-ticks 8 8 pins))
    :in-theory (union-theories '(ts-nc-next-pin nth car-cons cdr-cons (:e zp) (:e consp) (:e binary-+) (:e equal))
         (theory 'minimal-theory))))))
(local (defthmd ts-sumlatch-scan-entries
 (let ((start (ts-mp-state-at 8 pins prior)) (rows (ts-midhist-scan-rows 64 8 pins)))
 (implies (ts-sumlatch-run-p pc ell pos limit pins prior)
   (and (ts-nc-aligned-p pc 0 0 ell pos limit (ts-mp-env-at 0 pins prior))
     (ts-nc-scan-aligned 64 (+ 1 pc) rows nil ell pos limit start))))
 :hints (("Goal" :use ((:instance ts-midrms-one-normalization-entry-controls-all-656-square-sum-and-root-edges (n 8))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 8)))
    :in-theory (union-theories '(ts-sumlatch-run-p ts-midrms-aligned-p ts-midrms-coordinate ts-sumlatch-first-record-pin
        ts-sumlatch-entry-state ts-nc-aligned-p ts-nc-scan-aligned ts-mp-env-at (:e natp) (:e zp) (:e <) (:e binary-+)
        (:e loghead) (:e logtail) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-sumlatch-one-square-bound
 (let ((x (logext 16 word))) (and (natp (* x x)) (<= (* x x) 1073741824))) :rule-classes nil))
(local (defthmd ts-sumlatch-physical-vector-bound
 (let ((v (ts-sscan-sum-of-squares (ts-sscan-vector n prior))))
   (implies (natp n) (and (natp v) (<= v (* n 1073741824)))))
 :hints (("Goal" :induct (ts-sscan-vector n prior)
    :in-theory (e/d (ts-sscan-vector ts-sscan-sum-of-squares natp zp) (ts-x-word ts-sscan-square)))
   ("Subgoal *1/2" :use ((:instance ts-sumlatch-one-square-bound (word (ts-x-word (- 64 n) prior))))
    :in-theory (e/d (ts-sscan-vector ts-sscan-sum-of-squares ts-sscan-square natp zp) (ts-x-word logext))
    :do-not-induct t))))
(local (defthmd ts-sumlatch-bounds-fit
 (implies (and (natp v) (<= v 68719476736)) (unsigned-byte-p 48 v))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(defthmd ts-sumlatch-the-real-scale-instruction-reads-the-sum-of-all-64-original-squares
 (let ((sum (ts-sscan-ss (ts-mp-state-at 520 pins prior))) (v (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior))))
  (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior ram tape)
                (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))))
     (and (equal sum v) (unsigned-byte-p 48 sum))))
 :hints (("Goal" :use (ts-sumlatch-sites ts-sumlatch-scan-entries ts-ref-the-fitted-input-vector-is-the-trained-programs-activation-list
     ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 8))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 656) (i 520))
     (:instance ts-nc-one-entry-determines-all-eight-clocks (row 0) (n 8))
     ts-clear-the-fitted-eight-clock-instruction-writes-zero-to-the-sum
     (:instance ts-clear-clocks-preserve-the-original-activation-vector (n 64))
     (:instance ts-midhist-the-square-scan-records-are-the-original-ordered-eight-clock-rows (n 64) (k 8))
     (:instance ts-nc-a-reached-scan-determines-the-order-of-all-remaining-physical-ram-rows
        (n 64) (pc (+ 1 pc)) (chunks (ts-midhist-scan-rows 64 8 pins)) (prior (ts-mp-state-at 8 pins prior)) (next nil))
     (:instance ts-sscan-all-sixty-four-rows-compute-the-entry-ram-sum-of-squares
        (pc (+ 1 pc)) (chunks (ts-midhist-scan-rows 64 8 pins)) (prior (ts-mp-state-at 8 pins prior)))
     (:instance ts-sumlatch-physical-vector-bound (n 64)) (:instance ts-sumlatch-bounds-fit (v (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior)))))
    :in-theory (union-theories '(ts-sumlatch-run-p (:e ts-rms-sites) (:e natp) (:e <) (:e binary-+) (:e binary-*) (:e equal))
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-sumlatch-sum-register
 (equal (svex-eval (ts-rms-ss nil nil) (ts-qn-env p prior)) (ts-sscan-ss prior))
 :hints (("Goal" :in-theory (union-theories '(ts-sscan-ss ts-rms-ss ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-sumlatch-a-scale-fetch-captures-the-physical-square-sum
 (implies (and (member-equal pc (ts-rms-sites t)) (ts-factor-clock-p pc 0 (ts-qn-env p prior))
       (ts-qn-bits-p p) (unsigned-byte-p 48 (ts-sscan-ss prior)))
    (equal (ts-ff-frame-sum (ts-row-state-after prior p)) (ts-sscan-ss prior)))
 :hints (("Goal" :use ((:instance ts-rms-scale-fetch-released (env (ts-qn-env p prior)))
       (:instance ts-gm-a-reached-general-instruction-enables-its-clock (pcs (ts-rms-sites t)) (age 0) (env (ts-qn-env p prior)))
       (:instance ts-sumlatch-follow-sum (q nil)))
    :in-theory (union-theories '(ts-rms-side ts-rms-enable ts-rms-age ts-sumlatch-sum-register ts-factor-rising-env
       ts-ff-frame-the-sum-operand-reads-only-the-starting-register ts-product-clock-defined-size-makes-the-test-true
       m5d-vg-all ts-sumlatch-eval-bitand ts-row-eval-of-integer (:e ts-rms-sites) (:e integer-listp) (:e natp) (:e integerp)
       (:e 4vec-bitand) endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations
 (let ((sum (ts-ff-frame-sum (ts-mp-state-at 656 pins prior))))
  (implies (and (ts-sumlatch-run-p pc ell pos limit pins prior) (ts-ref-x-ram-agrees-p prior ram tape)
        (or (equal pc 2) (unsigned-byte-p 48 (ts-ff-frame-sum prior))))
    (and (unsigned-byte-p 48 sum) (equal sum (ts-sscan-sum-of-squares (ts-sscan-vector 64 prior))))))
 :hints (("Goal" :use (ts-sumlatch-the-real-scale-instruction-reads-the-sum-of-all-64-original-squares ts-sumlatch-sites
     (:instance ts-sumlatch-clock (i 520)) (:instance ts-sumlatch-next-state (i 520))
     (:instance ts-sumlatch-a-scale-fetch-captures-the-physical-square-sum (pc (+ 2 pc)) (p (nth 520 pins)) (prior (ts-mp-state-at 520 pins prior)))
     (:instance ts-sumlatch-the-scale-fetch-is-retained-through-the-entire-square-root (i 656)))
    :in-theory (union-theories '(ts-sumlatch-run-p ts-midrms-pc ts-midrms-age ts-mp-env-at commutativity-of-+
       (:e natp) (:e binary-+) (:e unary--) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-sumlatch-from-the-fifth-normalization-entry-the-sum-operand-and-temperature-one-token-follow-from-the-clock-history
 (let* ((prior (ts-mp-state-at 10384 all-pins entry)) (pins (nthcdr 10384 all-pins))
        (rom (acl2::stories260k-fixed-rom))
        (activated (ts-mp-state-at 258688 pins prior))
        (before (ts-fj-layer-state 39 4 pos ram tape))
        (cleared (ts-sscan-finish 64 zeros activated)) (products (ts-wv-after 64 0 86 4 before tape rows cleared))
        (scaled (ts-pr-after 64 scales products)) (after (ts-pv-after 64 records scaled))
        (out (acl2::tp-run-plan (acl2::tp-layer 4 pos) ram rom tape))
        (root-pins (ts-rad-window-pins read hold issue digits terminal held store))
        (frame (ts-ret-after 64 gains (ts-join-after-root clear chunks scale root-pins after)))
        (cross (ts-head-arithmetic-slot-env 1023 cdf-pins
            (ts-cdf-selection-entry clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins)))
        (words (ts-cdf-generator-words clears head-pins frame mass-pins rst rx))
        (scores (ts-head-maximum-reference-score-vector pos out tape)) (table (car (car (acl2::tp-get :exp rom)))))
 (implies (and (unsigned-byte-p 7 pos)
     (ts-ref-x-ram-agrees-p entry (ts-fj-layer-state 28 4 pos ram tape) tape)
     (ts-midrms-aligned-p 59 0 4 pos pos (nth 0 all-pins) entry) (ts-nc-live-window-p 269072 all-pins entry)
     (unsigned-byte-p 48 (ts-ff-frame-sum entry))
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use (ts-midhist-from-the-fifth-layer-square-sum-through-269072-consecutive-clocks-and-sampling-the-machine-commits-the-trained-token
     (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations
        (pc 59) (ell 4) (limit pos) (ram (ts-fj-layer-state 28 4 pos ram tape)) (pins all-pins) (prior entry))
     (:instance ts-sumlatch-the-first-two-clocks-retain-the-entry-operand-for-the-clear
        (pc 59) (ell 4) (limit pos) (pins all-pins) (prior entry))
     (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 269072) (i 656) (pins all-pins) (prior entry)))
    :in-theory (union-theories '(ts-sumlatch-run-p ts-midrms-domain (:e member-equal) (:e unsigned-byte-p) (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
