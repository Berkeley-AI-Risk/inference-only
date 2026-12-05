; Prove that the physical square-sum and square-root prefix supplies all 64 trained normalization writes from one original vector and carries the result through the sampled commit.
(in-package "SV")
(include-book "fitted-trained-layer-normalization-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd ts-midkeep-physical-den
 (equal (ts-rad-value pin prior)
        (4vec-concat 48 (svex-env-lookup (s14-public-register-key '("core" . "den_q")) prior) 0))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-value ts-mp-den ts-launch-word s14-public-limit-term ts-qn-env
   ts-row-eval-constant-width-concat ts-row-eval-of-integer ts-probability-variable-is-its-environment-binding
   ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding svex-env-lookup-of-append svar-fix-when-svar-p
   (:e ts-machine-tables) (:e s14-public-register-key) (:e svex-env-boundp) (:e svar-fix) (:e svar-p)
   (:e natp) (:e integerp) (:e mv-nth) (:e consp) (:e car) (:e cdr) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-den-state
 (equal (ts-rad-value p prior) (ts-ret-den-value prior))
 :hints (("Goal" :in-theory (union-theories '(ts-ret-den-value ts-midkeep-physical-den) (theory 'minimal-theory))))))
(local (defthmd ts-midkeep-entry-den
 (equal (svex-eval (ts-mp-den t nil) (ts-mp-env-at 0 pins prior)) (ts-ret-den-value prior))
 :hints (("Goal" :use ((:instance ts-midkeep-den-state (p (nth 0 pins))))
   :expand ((ts-mp-state-at 0 pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-rad-value (:e zp) (:e equal)) (theory 'minimal-theory))))))
(defun ts-midkeep-sites-p (pc) (member-equal pc '(6 7 8 9 63 64 65 66 94 95 96 97)))
(local (defthmd ts-midkeep-nonwriters
 (implies (ts-midkeep-sites-p pc)
  (and (unsigned-byte-p 8 pc) (not (member-equal pc *ts-ret-den-writers*)) (not (member-equal pc *ts-ret-x-writers*))))
 :hints (("Goal" :in-theory (enable ts-midkeep-sites-p member-equal)))))
(local (defthmd ts-midkeep-one-clock
 (implies (and (ts-qn-bits-p p) (ts-midkeep-sites-p (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior)))
        (unsigned-byte-p 48 (ts-ret-den-value prior)) (unsigned-byte-p 6 probe))
  (and (equal (ts-ret-den-value (ts-row-state-after prior p)) (ts-ret-den-value prior))
       (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior))))
 :hints (("Goal" :use ((:instance ts-midkeep-nonwriters (pc (svex-eval (ts-launch-observe :pc) (ts-qn-env p prior))))
      ts-ret-only-three-instructions-can-overwrite-any-activation-ram-cell
      (:instance ts-ret-only-six-instructions-can-overwrite-a-defined-denominator (q nil)))
    :in-theory (union-theories '(ts-midkeep-den-state) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-midkeep-history-p (pins prior)
 (if (endp pins) t
  (and (ts-qn-bits-p (car pins)) (ts-midkeep-sites-p (svex-eval (ts-launch-observe :pc) (ts-qn-env (car pins) prior)))
       (ts-midkeep-history-p (cdr pins) (ts-row-state-after prior (car pins))))))
(defthmd ts-midkeep-all-gain-scale-divide-and-clip-clocks-preserve-the-original-input-word-and-divisor
 (implies (and (ts-midkeep-history-p pins prior) (unsigned-byte-p 48 (ts-ret-den-value prior)) (unsigned-byte-p 6 probe))
  (and (equal (ts-ret-den-value (ts-row-replay pins prior)) (ts-ret-den-value prior))
       (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior))))
 :hints (("Goal" :induct (ts-row-replay pins prior)
    :in-theory (union-theories '((:induction ts-row-replay) ts-row-replay ts-midkeep-history-p endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-midkeep-one-clock (p (car pins)))) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midkeep-prep-site
 (implies (member-equal pc '(6 7 8 63 64 65 94 95 96)) (ts-midkeep-sites-p pc))
 :hints (("Goal" :in-theory (enable ts-midkeep-sites-p member-equal)))))
(local (defthmd ts-midkeep-clip-site
 (implies (member-equal pc *ts-midclip-sites*) (ts-midkeep-sites-p pc))
 :hints (("Goal" :in-theory (enable ts-midkeep-sites-p member-equal)))))
(local (defthmd ts-midkeep-prep-history
 (implies (ts-midclip-preparation-history-p pins prior) (ts-midkeep-history-p pins prior))
 :hints (("Goal" :induct (ts-row-replay pins prior)
  :in-theory (union-theories '((:induction ts-row-replay) ts-midclip-preparation-history-p ts-midclip-preparation-clock-p
       ts-midkeep-history-p ts-midkeep-prep-site endp) (theory 'minimal-theory))))))
(local (defthmd ts-midkeep-clip-history
 (implies (ts-midclip-clocks-p pc age pins prior) (ts-midkeep-history-p pins prior))
 :hints (("Goal" :induct (ts-midclip-clocks-p pc age pins prior)
  :in-theory (union-theories '((:induction ts-midclip-clocks-p) ts-midclip-clocks-p ts-qn-env ts-qn-bits-p ts-midclip-live-p ts-factor-clock-p
         ts-midkeep-history-p ts-midkeep-clip-site endp) (theory 'minimal-theory))))))
(local (defthmd ts-midkeep-history-append
 (equal (ts-midkeep-history-p (append left right) prior)
   (and (ts-midkeep-history-p left prior) (ts-midkeep-history-p right (ts-row-replay left prior))))
 :hints (("Goal" :induct (ts-row-replay left prior) :in-theory (e/d (ts-row-replay ts-midkeep-history-p binary-append)
      (ts-qn-bits-p ts-midkeep-sites-p ts-launch-observe ts-qn-env ts-row-state-after svex-eval))))))
(defun ts-midkeep-row-clocks-p (record base ell row prior)
 (let* ((pins (nth 0 record)) (clip (nth 5 record)) (prep (ts-midframe-prep record))
        (before (ts-row-replay prep prior)))
   (and (ts-layer-gain-fetch-p base ell row (nth 0 pins) (nth 1 pins) prior)
        (ts-midseq-row-prefix-p base pins prior)
        (ts-middiv-window-p (+ 2 base) (nth 18 pins) (nth 1 record) (nth 2 record) (nth 3 record)
                            (nth 4 record) (ts-mp-state-at 18 pins prior))
        (ts-midclip-clocks-p (+ 3 base) 0 clip before) (ts-midclip-address-history-p row clip before)
        (ts-midclip-preparation-history-p prep prior))))
(local (defthmd ts-midkeep-whole-row
 (implies (ts-midkeep-row-clocks-p record base ell row prior) (ts-midkeep-history-p (ts-midframe-pins record) prior))
 :hints (("Goal" :use ((:instance ts-midkeep-prep-history (pins (ts-midframe-prep record)))
   (:instance ts-midkeep-clip-history (pins (nth 5 record)) (age 0) (pc (+ 3 base)) (prior (ts-row-replay (ts-midframe-prep record) prior))))
   :in-theory (union-theories '(ts-midkeep-row-clocks-p ts-midframe-pins ts-midkeep-history-append) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-same-x-vector
 (implies (and (ts-midkeep-history-p pins prior) (ts-ref-x-ram-agrees-p prior ram tape)
        (unsigned-byte-p 48 (ts-ret-den-value prior)))
   (ts-ref-x-ram-agrees-p (ts-row-replay pins prior) ram tape))
 :hints (("Goal" :use ((:instance ts-midkeep-all-gain-scale-divide-and-clip-clocks-preserve-the-original-input-word-and-divisor
     (probe (ts-ref-x-ram-agrees-p-witness (ts-row-replay pins prior) ram tape)))
    (:instance ts-ref-x-ram-agrees-p-necc (probe (ts-ref-x-ram-agrees-p-witness (ts-row-replay pins prior) ram tape))))
   :expand ((ts-ref-x-ram-agrees-p (ts-row-replay pins prior) ram tape))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midkeep-den-width
 (implies (unsigned-byte-p 47 d) (unsigned-byte-p 48 d))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defun ts-midkeep-inputs-p (ram tape prior)
 (and (ts-ref-x-ram-agrees-p prior ram tape) (equal (ts-ret-den-value prior) (ts-midframe-den ram tape))
      (unsigned-byte-p 47 (ts-ret-den-value prior))))
(defthmd ts-midkeep-one-set-of-inputs-serves-a-row-and-survives-its-physical-write
 (let ((after (ts-row-replay (ts-midframe-pins record) prior)))
 (implies (and (ts-midkeep-inputs-p ram tape prior) (ts-midkeep-row-clocks-p record base ell row prior))
   (and (ts-midframe-row-p record base ell row ram tape prior) (ts-midkeep-inputs-p ram tape after))))
 :hints (("Goal" :use (ts-midkeep-whole-row (:instance ts-midkeep-den-width (d (ts-ret-den-value prior)))
      (:instance ts-midkeep-same-x-vector (pins (ts-midframe-pins record)))
      (:instance ts-midkeep-all-gain-scale-divide-and-clip-clocks-preserve-the-original-input-word-and-divisor
        (pins (ts-midframe-pins record)) (probe 0)))
    :in-theory (union-theories '(ts-midkeep-row-clocks-p ts-midframe-row-p ts-midkeep-inputs-p ts-midkeep-entry-den
       (:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defun ts-midkeep-clock-history-p (n row records base ell prior)
 (if (zp n) (endp records)
   (and (consp records) (ts-midkeep-row-clocks-p (car records) base ell row prior)
        (ts-midkeep-clock-history-p (1- n) (1+ row) (cdr records) base ell
          (ts-row-replay (ts-midframe-pins (car records)) prior)))))
(defthmd ts-midkeep-the-whole-normalization-sweep-uses-one-input-vector-and-one-divisor
 (implies (and (ts-midkeep-inputs-p ram tape prior) (ts-midkeep-clock-history-p n row records base ell prior))
  (and (ts-midframe-history-p n row records base ell ram tape prior)
       (ts-midkeep-inputs-p ram tape (ts-row-replay (ts-midframe-history-pins records) prior))))
 :hints (("Goal" :induct (ts-midkeep-clock-history-p n row records base ell prior)
    :in-theory (union-theories '((:induction ts-midkeep-clock-history-p) ts-midkeep-clock-history-p ts-midframe-history-p
       ts-midframe-history-pins ts-row-replay ts-head-logit-replay-of-appended-history zp atom endp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use ((:instance ts-midkeep-one-set-of-inputs-serves-a-row-and-survives-its-physical-write (record (car records))))
      :do-not '(preprocess) :do-not-induct t)))

(local (defun ts-midkeep-root-count (n) (if (zp n) 0 (1+ (ts-midkeep-root-count (1- n))))))

(local (defthmd ts-midkeep-root-window-preserves-a-cell
 (implies (and (member-equal pc *ts-sscan-sites*) (ts-ssm-window-p n pc pins prior) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-mp-state-at n pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-midkeep-root-count n) :in-theory (union-theories '((:induction ts-midkeep-root-count)
     ts-ssm-window-p ts-mp-state-at ts-factor-clock-p ts-mp-env-at) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance ts-sscan-each-normalization-clock-preserves-every-activation-ram-word
        (p (nth (1- n) pins)) (prior (ts-mp-state-at (1- n) pins prior))))))))

(local (defthmd ts-midkeep-root-scan-preserves-a-cell
 (implies (and (ts-sscan-aligned-p n pc chunks prior) (member-equal pc *ts-sscan-sites*) (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-sscan-finish n chunks prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-sscan-finish n chunks prior)
   :in-theory (union-theories '((:induction ts-sscan-finish) ts-sscan-finish ts-sscan-aligned-p ts-midkeep-root-window-preserves-a-cell)
                              (theory 'minimal-theory))))))
(local (defthmd ts-midkeep-root-cursor-fields
 (and (equal (nth 0 (ts-body-state env)) (svex-eval (ts-launch-observe :busy) env))
      (equal (nth 1 (ts-body-state env)) (svex-eval (ts-launch-observe :fault) env))
      (equal (nth 2 (ts-body-state env)) (svex-eval (ts-launch-observe :pc) env))
      (equal (nth 3 (ts-body-state env)) (svex-eval (ts-launch-observe :age) env)))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
                         (:e binary-+) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd ts-midkeep-root-fields
 (implies (unsigned-byte-p 7 age)
  (let ((s (ts-rc-coordinate pc age ell pos limit)))
   (and (equal (nth 0 s) 1) (equal (nth 1 s) 0) (equal (nth 2 s) pc) (equal (nth 3 s) age) (equal (nth 8 s) pos))))
 :hints (("Goal" :in-theory (union-theories '(ts-rc-coordinate unsigned-byte-p integer-range-p
      nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
     (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-root-current-age
 (implies (and (natp age) (natp stop) (<= stop 128) (consp pins) (equal (+ age (len pins)) stop))
   (and (unsigned-byte-p 7 age) (natp (1+ age)) (equal (+ (1+ age) (len (cdr pins))) stop)))
 :hints (("Goal" :expand (len pins) :in-theory (enable unsigned-byte-p integer-range-p natp) :do-not-induct t))))
(local (defthmd ts-midkeep-root-window-length
 (equal (len (append a b)) (+ (len a) (len b)))
 :hints (("Goal" :induct (len a) :in-theory (enable len binary-append)))))
(local (defthmd ts-midkeep-root-layout
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
 (implies (and (equal (len digits) 22) (equal (len held) 101))
   (and (equal (len pins) 128) (equal (car (append pins future)) read))))
 :hints (("Goal" :in-theory (union-theories '(ts-rad-window-pins ts-midkeep-root-window-length binary-append len endp
       car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e len) (:e binary-+) (:e equal)) (theory 'minimal-theory))
        :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-midkeep-root-aligned-root-clock-preserves-original-x
 (implies (and (member-equal site '(5 62 93)) (unsigned-byte-p 7 age) (ts-rc-aligned-p site age ell pos limit p prior) (ts-qn-bits-p p) (unsigned-byte-p 6 probe))
      (equal (ts-x-word probe (ts-row-state-after prior p)) (ts-x-word probe prior)))
 :hints (("Goal" :use ((:instance ts-midkeep-root-cursor-fields (env (ts-qn-env p prior)))
                (:instance ts-midkeep-root-fields (pc site))
                ts-sscan-each-normalization-clock-preserves-every-activation-ram-word)
    :in-theory (union-theories '(ts-rc-site-p ts-rc-aligned-p member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e member-equal) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-root-the-root-history-preserves-every-original-x-cell
 (implies (and (natp age) (natp stop) (<= stop 128) (equal (+ age (len pins)) stop)
       (ts-rc-site-p site ell pos limit) (ts-clearing-clock-pins-p pins prior)
       (ts-rc-aligned-p site age ell pos limit (car (append pins future)) prior)
       (unsigned-byte-p 6 probe))
    (equal (ts-x-word probe (ts-row-replay pins prior)) (ts-x-word probe prior)))
 :hints (("Goal" :induct (ts-qn-progress-induct age pins prior)
    :in-theory (union-theories '((:induction ts-qn-progress-induct) ts-clearing-clock-pins-p
          ts-qn-bits-p ts-qn-env ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal))
          (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-midkeep-root-current-age (:instance ts-midkeep-root-aligned-root-clock-preserves-original-x (p (car pins)))
        (:instance ts-rc-an-uncancelled-clock-advances-the-root-and-program-together (pc site)
                  (p (car pins)) (q (car (append (cdr pins) future)))))
    :in-theory (union-theories '(ts-rc-site-p ts-clearing-clock-pins-p ts-qn-bits-p ts-qn-env ts-row-replay binary-append endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(defun ts-midkeep-root-window-p (pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
  (and (member-equal pc '(2 59)) (ts-nc-entry-p pc ell pos limit clear chunks scale prior)
       (or (equal pc 2) (unsigned-byte-p 48 (svex-eval (ts-rms-ss t nil) (ts-mp-env-at 2 clear prior))))
       (equal (len digits) 22) (equal (len held) 101)
       (ts-clearing-clock-pins-p pins (ts-clear-root-entry clear chunks scale prior)))))
(local (defthmd ts-midkeep-root-sites
 (implies (member-equal pc '(2 59))
   (and (member-equal pc *ts-sscan-sites*) (member-equal (+ 1 pc) *ts-sscan-sites*) (member-equal (+ 2 pc) *ts-sscan-sites*)
     (implies (equal pc 2) (member-equal pc '(2 90)))))
 :hints (("Goal" :in-theory (enable member-equal)))))
(defthmd ts-midkeep-the-656-square-sum-and-square-root-clocks-preserve-every-layer-input
 (let ((pins (ts-rad-window-pins read hold issue digits terminal held store)))
  (implies (and (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
                (unsigned-byte-p 6 probe))
   (equal (ts-x-word probe (ts-join-after-root clear chunks scale pins prior)) (ts-x-word probe prior))))
 :hints (("Goal" :use (ts-midkeep-root-sites (:instance ts-midkeep-root-layout (future nil))
    (:instance ts-nc-one-entry-gives-the-full-ordered-scan-and-reaches-the-root)
    (:instance ts-midkeep-root-window-preserves-a-cell (n 8) (pins clear))
    (:instance ts-midkeep-root-scan-preserves-a-cell (n 64) (pc (+ 1 pc)) (prior (ts-mp-state-at 8 clear prior)))
    (:instance ts-midkeep-root-window-preserves-a-cell (n 8) (pc (+ 2 pc)) (pins scale) (prior (ts-clear-scan-end clear chunks prior)))
    (:instance ts-midkeep-root-the-root-history-preserves-every-original-x-cell (site (+ 3 pc)) (age 0) (stop 128) (future nil)
        (pins (ts-rad-window-pins read hold issue digits terminal held store)) (prior (ts-clear-root-entry clear chunks scale prior))))
   :in-theory (union-theories '(ts-midkeep-root-window-p ts-join-after-root ts-clear-root-entry ts-clear-scan-end
      (:e binary-+) (:e natp) (:e <) (:e equal) acl2::unicity-of-0 fix (:t len)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
(local (defthmd ts-midkeep-root-ram
 (let ((after (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
  (implies (and (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
      (ts-ref-x-ram-agrees-p prior ram tape)) (ts-ref-x-ram-agrees-p after ram tape)))
 :hints (("Goal" :use ((:instance ts-midkeep-the-656-square-sum-and-square-root-clocks-preserve-every-layer-input
    (probe (ts-ref-x-ram-agrees-p-witness (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior) ram tape)))
   (:instance ts-ref-x-ram-agrees-p-necc
    (probe (ts-ref-x-ram-agrees-p-witness (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior) ram tape))))
  :expand ((:free (p) (ts-ref-x-ram-agrees-p (ts-join-after-root clear chunks scale p prior) ram tape)))
  :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-narrow-root (implies (unsigned-byte-p 23 d) (unsigned-byte-p 47 d))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))
(defthmd ts-midkeep-the-physical-layer-root-establishes-the-original-vector-and-program-divisor
 (let ((after (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
  (implies (and (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
           (ts-ref-x-ram-agrees-p prior ram tape))
   (ts-midkeep-inputs-p ram tape after)))
 :hints (("Goal" :use (ts-midkeep-root-sites ts-midkeep-root-ram
      (:instance ts-midkeep-narrow-root (d (ts-ret-den-value (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))))
      ts-ref-the-fitted-input-vector-is-the-trained-programs-activation-list
      (:instance ts-nc-a-single-normalizer-entry-computes-the-positive-denominator-of-the-original-activation-vector (next nil)))
    :in-theory (union-theories '(ts-midkeep-root-window-p ts-midkeep-inputs-p ts-midframe-den ts-join-after-root ts-ret-den-value)
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midkeep-reference-keeps-the-source-activation
 (implies (and (unsigned-byte-p 6 probe) (natp ell))
  (equal (acl2::tp-read (list :x probe) (ts-midframe-program base ell pos ram tape) (acl2::stories260k-fixed-rom) tape)
         (acl2::tp-read (list :x probe) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance acl2::s14-real-rms-program-computes-64-a16-coordinates-with-positive-divisor
       (acl2::q probe) (acl2::gain (ts-layer-gain-role base)) (acl2::ell ell) (acl2::pos pos)
       (acl2::ram ram) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::tape tape)))
    :in-theory (union-theories '(ts-midframe-program unsigned-byte-p integer-range-p natp (:e expt) (:e <) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-midkeep-original-vector-matches-the-finished-program-as-well
 (implies (and (natp ell) (ts-ref-x-ram-agrees-p prior ram tape))
   (ts-ref-x-ram-agrees-p prior (ts-midframe-program base ell pos ram tape) tape))
 :hints (("Goal" :use ((:instance ts-ref-x-ram-agrees-p-necc
       (probe (ts-ref-x-ram-agrees-p-witness prior (ts-midframe-program base ell pos ram tape) tape)))
     (:instance ts-midkeep-reference-keeps-the-source-activation
       (probe (ts-ref-x-ram-agrees-p-witness prior (ts-midframe-program base ell pos ram tape) tape))))
    :expand ((ts-ref-x-ram-agrees-p prior (ts-midframe-program base ell pos ram tape) tape))
    :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-midkeep-the-complete-layer-normalization-generates-all-matrix-inputs-and-retains-the-original-residual
 (let* ((root (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior))
        (frame (ts-row-replay (ts-midframe-history-pins records) root)) (model (ts-midframe-program (+ 4 pc) ell pos ram tape)))
  (implies (and (natp ell) (ts-ref-x-ram-agrees-p prior ram tape)
       (ts-midkeep-root-window-p pc ell pos limit clear chunks scale read hold issue digits terminal held store prior)
       (ts-midkeep-clock-history-p 64 0 records (+ 4 pc) ell root))
    (and (ts-head-logit-frame-realizes-reference-normalization-p frame model tape) (ts-ref-x-ram-agrees-p frame model tape))))
 :hints (("Goal" :use (ts-midkeep-the-physical-layer-root-establishes-the-original-vector-and-program-divisor
    (:instance ts-midkeep-the-whole-normalization-sweep-uses-one-input-vector-and-one-divisor (n 64) (row 0) (base (+ 4 pc))
      (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-midframe-the-attention-and-feed-forward-sweeps-establish-the-reference-frame-required-by-the-matrices
      (base (+ 4 pc)) (prior (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))
    (:instance ts-midkeep-original-vector-matches-the-finished-program-as-well (base (+ 4 pc))
      (prior (ts-row-replay (ts-midframe-history-pins records)
                   (ts-join-after-root clear chunks scale (ts-rad-window-pins read hold issue digits terminal held store) prior)))))
   :in-theory (union-theories '(ts-midkeep-inputs-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-midkeep-real-plan-cuts
 (let ((plan (acl2::tp-layer ell pos)))
  (and (equal (take 4 plan) (acl2::tp-rms :an :x 64 ell pos))
       (equal (take 32 plan) (append (take 28 plan) (acl2::tp-rms :fn :x 64 ell pos)))))))
(local (defthmd ts-midkeep-layer-cuts
 (and (equal (ts-midframe-program 6 ell pos ram tape) (ts-fj-layer-state 4 ell pos ram tape))
      (equal (ts-midframe-program 63 ell pos (ts-fj-layer-state 28 ell pos ram tape) tape) (ts-fj-layer-state 32 ell pos ram tape)))
 :hints (("Goal" :in-theory (e/d (ts-midframe-program ts-fj-layer-state acl2::s14-m1-layer-state ts-midkeep-real-plan-cuts
      acl2::s14-splitting-a-reference-plan-preserves-execution)
       (acl2::tp-rms acl2::tp-layer acl2::tp-run-plan take binary-append (:e acl2::stories260k-fixed-rom)))
    :do-not-induct t))))
(defthmd ts-midkeep-from-the-fifth-layer-square-sum-through-sampling-the-netlist-writes-the-trained-token
 (let* ((root (ts-join-after-root norm-clear norm-squares norm-scale (ts-rad-window-pins norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store) entry))
        (prior (ts-row-replay (ts-midframe-history-pins norm-rows) root))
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
 (implies (and (unsigned-byte-p 7 pos) (ts-matrix-aligned-p 67 0 0 0 4 pos pos (ts-mp-env-at 0 pins prior))
     (ts-ff-frame-aux-p prior)
     (ts-ref-x-ram-agrees-p entry (ts-fj-layer-state 28 4 pos ram tape) tape)
     (ts-midkeep-root-window-p 59 4 pos pos norm-clear norm-squares norm-scale norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store entry)
     (ts-midkeep-clock-history-p 64 0 norm-rows 63 4 root)
     (ts-dual-lut-ready-p prior) (ts-nc-live-window-p 258688 pins prior)
     (ts-ms-live 64 84 zeros activated) (ts-ms-rows-live 64 86 rows cleared) (ts-sc-live-rows 64 86 scales products)
     (ts-pc-live-rows 64 88 records scaled)
     (ts-pc-head-clock-trace-p clear chunks scale read hold issue digits terminal held store after gains clears head-pins)
     (ts-join-sampling-clocks-p clears head-pins frame mass-pins rst rx rotate-rst rotate-rx product-pins cdf-pins))
   (and (equal (svex-eval (ts-cdf-commit-form) cross) 1)
        (equal (svex-eval (ts-row-pre-contact-term "tape_write") cross) 1)
        (equal (svex-eval (ts-cdf-tape-payload) cross) (car (acl2::ts-sample scores table words))))))
 :hints (("Goal" :use ((:instance ts-midkeep-the-complete-layer-normalization-generates-all-matrix-inputs-and-retains-the-original-residual
       (pc 59) (ell 4) (limit pos) (ram (ts-fj-layer-state 28 4 pos ram tape)) (prior entry) (records norm-rows)
       (clear norm-clear) (chunks norm-squares) (scale norm-scale) (read norm-read) (hold norm-hold) (issue norm-issue)
       (digits norm-digits) (terminal norm-terminal) (held norm-held) (store norm-store))
      (:instance ts-dual-from-the-first-gate-clear-through-activation-and-sampling-the-machine-commits-the-trained-token
        (prior (ts-row-replay (ts-midframe-history-pins norm-rows) (ts-join-after-root norm-clear norm-squares norm-scale (ts-rad-window-pins norm-read norm-hold norm-issue norm-digits norm-terminal norm-held norm-store) entry)))))
    :in-theory (union-theories '(ts-midkeep-layer-cuts (:e binary-+) (:e natp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
