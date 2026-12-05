; Prove the full eight-clock update of one attention score or value row and preservation of every other row in its physical bank.
(in-package "SV")
(include-book "fitted-trained-attention-write-ports" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (defthmd ts-awr-install-at-one-address
  (implies (and (unsigned-byte-p 10 row)
                (unsigned-byte-p 10 probe)
                (unsigned-byte-p 4 off)
                (equal (svex-eval base env) (* 16 row)))
           (equal (s14-scratch-vector-bit 16384 (+ (* 16 probe) off)
                    (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env))
                  (if (equal probe row)
                      (4vec-concat 1 (svex-eval (nth off lanes) env) 0)
                    (s14-scratch-vector-bit 16384 (+ (* 16 probe) off)
                      (svex-eval old env)))))
  :hints (("Goal"
           :use ((:instance s14-any-native-block-write-changes-only-its-own-address-at-every-lane
                            (w 16) (slot row) (raw (svex-eval old env)))
                 (:instance ts-head-activation-install-lanes-denote-native-writes (n 16)))
           :in-theory (e/d (s14-native-scratch-cell-limit s14-scratch-block-widthp
                            s14-scratch-logical-rowp s14-scratch-word-address
                            s14-scratch-row-base unsigned-byte-p)
                           (s14-scratch-vector-bit svex-eval s14-scratch-applied-write-values))
           :do-not-induct t))))
(local (defthmd ts-awr-lane-of-word
  (implies (and (unsigned-byte-p 10 row) (unsigned-byte-p 4 off))
           (equal (4vec-part-select off 1 (4vec-part-select (* 16 row) 16 word))
                  (s14-scratch-vector-bit 16384 (+ (* 16 row) off) word)))
  :hints (("Goal" :in-theory (e/d (s14-scratch-vector-bit 4vec-part-select 4vec-zero-ext
                                   4vec-concat 4vec-rsh 4vec-shift-core 2vec-p 2vec->val
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                                   bitops::logbitp-of-logapp-split unsigned-byte-p)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-awr-one-lane-of-a-whole-word-write
 (implies (and (unsigned-byte-p 10 row) (unsigned-byte-p 10 probe) (unsigned-byte-p 4 off) (equal (len lanes) 16)
               (equal (svex-eval base env) (* 16 row)))
  (equal (4vec-part-select off 1 (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)))
    (4vec-part-select off 1 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
          (4vec-part-select (* 16 probe) 16 (svex-eval old env))))))
 :hints (("Goal" :use (ts-awr-install-at-one-address
   (:instance ts-awr-lane-of-word (row probe) (word (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)))
   (:instance ts-awr-lane-of-word (row probe) (word (svex-eval old env)))
   (:instance ts-sampler-packed-svex-bit-is-the-addressed-term (bits lanes)))
   :cases ((equal probe row))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp (:e expt) (:e integerp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-plane-index
 (implies (and (posp n) (<= n 16)) (and (unsigned-byte-p 4 (1- n)) (natp (1- n)) (<= (1- n) 16)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p posp natp)))))
(local (defthmd ts-awr-every-bit-of-the-updated-row
 (implies (and (natp n) (<= n 16) (unsigned-byte-p 10 row) (unsigned-byte-p 10 probe) (equal (len lanes) 16)
         (equal (svex-eval base env) (* 16 row)))
  (equal (ts-norm-low-slices n (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)))
         (ts-norm-low-slices n (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
             (4vec-part-select (* 16 probe) 16 (svex-eval old env))))))
 :hints (("Goal" :induct (ts-norm-low-slices n a) :in-theory (union-theories '((:induction ts-norm-low-slices) zp natp ts-norm-low-slices) (theory 'minimal-theory)))
    ("Subgoal *1/2" :use (ts-awr-plane-index (:instance ts-awr-one-lane-of-a-whole-word-write (off (1- n))))
      :in-theory (union-theories '(ts-norm-low-slices posp natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-awr-equal-bits-give-equal-planes
 (implies (equal (ts-norm-low-slices 16 a) (ts-norm-low-slices 16 b))
   (equal (4vec-concat 16 a 0) (4vec-concat 16 b 0))) :rule-classes nil))
(defthmd ts-awr-a-sixteen-lane-write-replaces-just-the-addressed-word
 (implies (and (unsigned-byte-p 10 row) (unsigned-byte-p 10 probe) (equal (len lanes) 16)
               (equal (svex-eval base env) (* 16 row)))
  (equal (4vec-concat 16 (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)) 0)
         (4vec-concat 16 (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env)
           (4vec-part-select (* 16 probe) 16 (svex-eval old env))) 0)))
 :hints (("Goal" :use ((:instance ts-awr-every-bit-of-the-updated-row (n 16))
     (:instance ts-awr-equal-bits-give-equal-planes
         (a (4vec-part-select (* 16 probe) 16 (svex-eval (ts-head-activation-install-lanes 16 base lanes old) env)))
         (b (if (equal probe row) (svex-eval (ts-row-pack-bits lanes) env) (4vec-part-select (* 16 probe) 16 (svex-eval old env))))))
     :in-theory (union-theories '((:e natp) (:e <) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-awr-plane-ignores-upper-framing
  (implies (unsigned-byte-p 10 row)
   (equal (4vec-part-select (* 16 row) 16 (4vec-concat 16384 word 0)) (4vec-part-select (* 16 row) 16 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))

(local (defthmd ts-awr-frame32
  (implies (unsigned-byte-p 9 row)
   (equal (4vec-part-select (* 32 row) 32 (4vec-concat 16384 word 0)) (4vec-part-select (* 32 row) 32 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil))))
(local (defthmd ts-awr-lookup
  (implies (ts-head-weight-path-compatible-p path)
   (equal (svex-eval (ts-add-reg path nil) (ts-qn-env p prior))
          (svex-env-lookup (s14-public-register-key path) prior)))
 :hints (("Goal" :in-theory (union-theories '(ts-head-weight-path-compatible-p ts-qn-env ts-add-reg
   ts-probability-variable-is-its-environment-binding ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
   svex-env-lookup-of-append svar-fix-when-svar-p car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
  (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-path-ok
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)))
   (ts-head-weight-path-compatible-p (ts-ard-path bank plane "ram_MEM")))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-planes member-equal car-cons cdr-cons (:e ts-ard-path)
      (:e ts-head-weight-path-compatible-p) (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-awr-before
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)))
   (equal (svex-eval (ts-aw-ram bank plane nil) (ts-qn-env pin prior)) (svex-env-lookup (s14-public-register-key (ts-ard-path bank plane "ram_MEM")) prior)))
 :hints (("Goal" :use ((:instance ts-awr-lookup (path (ts-ard-path bank plane "ram_MEM")) (p pin)) ts-awr-path-ok)
   :in-theory (union-theories '(ts-aw-ram) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-after
 (implies (ts-qn-bits-p pin)
   (equal (svex-env-lookup (s14-public-register-key (ts-ard-path bank plane "ram_MEM")) (ts-row-state-after prior pin))
          (svex-eval (ts-aw-ram bank plane t) (ts-qn-env pin prior))))
 :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name (ts-ard-path bank plane "ram_MEM")) (rst (car pin)) (rx (cadr pin))))
   :in-theory (union-theories '(ts-aw-ram ts-add-reg ts-qn-bits-p ts-qn-env ts-row-state-after car-cons cdr-cons) (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))
(defun ts-awr-installed (bank plane)
 (let ((base (ts-aw-base bank plane)) (lanes (ts-aw-data bank plane)) (old (ts-aw-ram bank plane nil)))
    (if (ts-ard-wide bank) (ts-row-install-lanes 32 base lanes old) (ts-head-activation-install-lanes 16 base lanes old))))
(local (defthmd ts-awr-next
 (let ((en (svex-eval (ts-aw-enable bank plane) env)))
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (bitp en))
   (equal (svex-eval (ts-aw-ram bank plane t) env) (4vec-concat 16384 (if (equal en 1) (svex-eval (ts-awr-installed bank plane) env)
                (svex-eval (ts-aw-ram bank plane nil) env)) 0))))
 :hints (("Goal" :use (ts-aw-all-seven-attention-write-planes-implement-the-native-lane-update)
   :in-theory (union-theories '(ts-aw-expected ts-awr-installed ts-row-eval-constant-width-concat ts-row-eval-enabled-expression
          ts-row-eval-of-integer (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-lanes-length
 (equal (len (ts-aw-inputs bank plane n)) (nfix n))
 :hints (("Goal" :induct (ts-aw-inputs bank plane n) :in-theory (e/d (ts-aw-inputs len nfix) (ts-aw-lane ts-kcell-arg ts-ard-width))))))
(defun ts-awr-row-p (bank row) (unsigned-byte-p (if (ts-ard-wide bank) 9 10) row))
(defun ts-awr-word (bank plane probe prior)
 (4vec-concat (ts-ard-width bank) (ts-ard-plane-word bank plane probe prior) 0))
(local (defthmd ts-awr-installed-word
 (let* ((w (ts-ard-width bank)) (old (ts-aw-ram bank plane nil)) (lanes (ts-aw-data bank plane)))
  (implies (and (ts-awr-row-p bank row) (ts-awr-row-p bank probe) (equal (svex-eval (ts-aw-base bank plane) env) (* w row)))
   (equal (4vec-concat w (4vec-part-select (* w probe) w (svex-eval (ts-awr-installed bank plane) env)) 0)
      (4vec-concat w (if (equal row probe) (svex-eval (ts-row-pack-bits lanes) env) (4vec-part-select (* w probe) w (svex-eval old env))) 0))))
 :hints (("Goal" :use ((:instance ts-awr-a-sixteen-lane-write-replaces-just-the-addressed-word (base (ts-aw-base bank plane))
                    (lanes (ts-aw-data bank plane)) (old (ts-aw-ram bank plane nil)))
           (:instance ts-gw-a-thirty-two-lane-write-replaces-just-the-addressed-word (base (ts-aw-base bank plane))
                    (lanes (ts-aw-data bank plane)) (old (ts-aw-ram bank plane nil))))
    :cases ((ts-ard-wide bank)) :in-theory (union-theories '(ts-ard-width ts-awr-row-p ts-awr-installed ts-aw-data ts-awr-lanes-length
        (:e nfix) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-awr-framed
 (let ((w (ts-ard-width bank)))
 (implies (and (ts-awr-row-p bank probe) (equal next (4vec-concat 16384 word 0)))
    (equal (4vec-concat w (4vec-part-select (* w probe) w next) 0)
           (4vec-concat w (4vec-part-select (* w probe) w word) 0))))
 :hints (("Goal" :cases ((ts-ard-wide bank)) :in-theory (union-theories '(ts-ard-width ts-awr-row-p
       ts-awr-frame32 ts-awr-plane-ignores-upper-framing) (theory 'minimal-theory))))))
(defthmd ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-awr-row-p bank probe)
    (ts-qn-bits-p pin) (equal (svex-eval (ts-aw-enable bank plane) (ts-qn-env pin prior)) 0))
  (equal (ts-awr-word bank plane probe (ts-row-state-after prior pin)) (ts-awr-word bank plane probe prior)))
 :hints (("Goal" :use (ts-awr-before ts-awr-after (:instance ts-awr-next (env (ts-qn-env pin prior)))
    (:instance ts-awr-framed (next (svex-eval (ts-aw-ram bank plane t) (ts-qn-env pin prior)))
         (word (svex-eval (ts-aw-ram bank plane nil) (ts-qn-env pin prior)))))
   :in-theory (union-theories '(ts-awr-word ts-ard-plane-word (:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane
 (let* ((env (ts-qn-env pin prior)) (w (ts-ard-width bank)))
 (implies (and (member-equal bank *ts-aw-banks*) (member-equal plane (ts-ard-planes bank)) (ts-awr-row-p bank probe)
    (ts-awr-row-p bank row) (ts-qn-bits-p pin) (equal (svex-eval (ts-aw-enable bank plane) env) 1)
    (equal (svex-eval (ts-aw-base bank plane) env) (* w row)))
  (equal (ts-awr-word bank plane probe (ts-row-state-after prior pin))
     (if (equal row probe) (4vec-concat w (svex-eval (ts-row-pack-bits (ts-aw-data bank plane)) env) 0)
         (ts-awr-word bank plane probe prior)))))
 :hints (("Goal" :use (ts-awr-before ts-awr-after (:instance ts-awr-next (env (ts-qn-env pin prior)))
    (:instance ts-awr-installed-word (env (ts-qn-env pin prior))) (:instance ts-awr-framed
       (next (svex-eval (ts-aw-ram bank plane t) (ts-qn-env pin prior)))
       (word (svex-eval (ts-awr-installed bank plane) (ts-qn-env pin prior)))))
   :cases ((equal row probe)) :in-theory (union-theories '(ts-awr-word ts-ard-plane-word (:e bitp) (:e equal))
           (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-awr-index-size
 (implies (and (member-equal site *ts-ard-sites*) (ts-ard-coordinates-p site head col inner))
   (unsigned-byte-p (if (ts-ard-wide (ts-ard-bank site)) 9 10) (ts-ard-index site head col inner)))
 :hints (("Goal" :in-theory (e/d (ts-ard-coordinates-p ts-ard-index ts-ard-wide ts-ard-bank ts-ard-grid-p ts-ard-component-p
   member-equal unsigned-byte-p-of-logapp unsigned-byte-p integer-range-p) (logapp))))))
(local (defthmd ts-awr-next-at-eight
 (equal (ts-mp-state-at 8 pins prior) (ts-row-state-after (ts-mp-state-at 7 pins prior) (nth 7 pins)))
 :hints (("Goal" :expand ((ts-mp-state-at 8 pins prior)) :in-theory (union-theories '((:e zp) (:e binary-+)) (theory 'minimal-theory))))))
(defun ts-awr-destination (v head col inner) (ts-ard-index (ts-aw-site (ts-krd-pc v)) head col inner))
(local (defthmd ts-awr-legal-destination
 (implies (ts-aw-addr-p (ts-krd-pc v) head col inner env)
   (ts-awr-row-p (if v :att :score) (ts-awr-destination v head col inner)))
 :hints (("Goal" :cases (v) :use ((:instance ts-awr-index-size (site (ts-aw-site (ts-krd-pc v)))))
    :in-theory (union-theories '(ts-aw-addr-p ts-aw-coord-p ts-awr-destination ts-awr-row-p ts-krd-pc (:e ts-aw-site) (:e ts-ard-bank))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defun ts-awr-dot-store-p (v head col inner ell pins prior)
 (and (ts-asum-window-p v head col inner ell pins prior) (ts-qn-bits-p (nth 7 pins))
   (ts-aw-addr-p (ts-krd-pc v) head col inner (ts-mp-env-at 7 pins prior))))
(local (defthmd ts-awr-finished-plane
 (let* ((bank (if v :att :score)) (w (ts-ard-width bank)) (row (ts-awr-destination v head col inner)))
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (member-equal plane (ts-ard-planes bank)) (ts-awr-row-p bank probe))
  (equal (ts-awr-word bank plane probe (ts-mp-state-at 8 pins prior))
   (if (equal row probe)
      (4vec-concat w (loghead (ts-aw-plane-width v plane) (logtail (ts-aw-plane-shift v plane) (ts-asum-value v head col inner ell prior))) 0)
      (ts-awr-word bank plane probe (ts-mp-state-at 7 pins prior))))))
 :hints (("Goal" :cases (v) :use (ts-aw-both-attention-dot-products-drive-the-original-three-word-result-address-and-strobe-onto-all-physical-write-ports
   (:instance ts-awr-legal-destination (env (ts-mp-env-at 7 pins prior))) (:instance ts-awr-an-enabled-write-replaces-only-one-word-of-the-selected-physical-ram-plane
       (bank (if v :att :score)) (pin (nth 7 pins)) (prior (ts-mp-state-at 7 pins prior)) (row (ts-awr-destination v head col inner))))
  :in-theory (union-theories '(ts-awr-next-at-eight ts-awr-destination ts-mp-env-at ts-awr-dot-store-p ts-aw-write-word svex-rewrite-top-correct
       (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-awr-reassemble-result
 (implies (integerp x)
 (and (equal (ts-ard-pack :score (4vec-concat 16 (loghead 16 x) 0) (4vec-concat 16 (loghead 16 (logtail 16 x)) 0)
                   (4vec-concat 16 (loghead 8 (logtail 32 x)) 0)) (loghead 40 x))
      (equal (ts-ard-pack :att (4vec-concat 32 (loghead 32 x) 0) (4vec-concat 32 (loghead 24 (logtail 32 x)) 0) 0) (loghead 56 x))))))
(local (fgl::def-fgl-thm ts-awr-pack-framed-planes
 (and (equal (ts-ard-pack :score (4vec-concat 16 a 0) (4vec-concat 16 b 0) (4vec-concat 16 c 0)) (ts-ard-pack :score a b c))
      (equal (ts-ard-pack :att (4vec-concat 32 a 0) (4vec-concat 32 b 0) 0) (ts-ard-pack :att a b 0)))))
(local (defthmd ts-awr-word-from-framed-planes
 (implies (member-equal bank '(:score :att))
 (equal (ts-ard-word bank probe state0)
    (ts-ard-pack bank (ts-awr-word bank 0 probe state0) (ts-awr-word bank 1 probe state0) (if (eq bank :score) (ts-awr-word bank 2 probe state0) 0))))
 :hints (("Goal" :in-theory (union-theories '(ts-ard-word ts-awr-word ts-awr-pack-framed-planes (:e ts-ard-width)
    member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-awr-shift-zero
 (implies (integerp x) (equal (logtail 0 x) x))))
(defthmd ts-awr-the-completed-dot-product-store-writes-the-correct-score-or-attention-word-and-preserves-the-other-rows
 (let ((bank (if v :att :score)) (row (ts-awr-destination v head col inner)))
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (ts-awr-row-p bank probe))
   (equal (ts-ard-word bank probe (ts-mp-state-at 8 pins prior))
          (if (equal row probe) (loghead (if v 56 40) (ts-asum-value v head col inner ell prior))
               (ts-ard-word bank probe (ts-mp-state-at 7 pins prior)))) ))
 :hints (("Goal" :cases (v (equal probe (ts-awr-destination v head col inner)))
     :use ((:instance ts-awr-finished-plane (plane 0)) (:instance ts-awr-finished-plane (plane 1)) (:instance ts-awr-finished-plane (plane 2))
        (:instance ts-awr-reassemble-result (x (ts-asum-value v head col inner ell prior))))
     :in-theory (union-theories '(ts-awr-word-from-framed-planes ts-asum-value ts-aw-plane-width ts-aw-plane-shift (:e binary-*) (:e nfix) ts-awr-shift-zero
       (:e ts-ard-planes) (:e ts-ard-width) (:t loghead) (:e member-equal) (:e equal) (:e logtail)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)))

(defun ts-awr-before-store ()
 (m5d-vg-all (list (ts-gm-sites '(43 51)) (ts-head-clock-sized 7 (ts-launch-observe :age))
   (m5d-vg-test '=== (m5d-vg-test '=== (ts-launch-observe :age) 7) 0))))
(defun ts-awr-no-write-port (bank actual) (ts-qd-selected (ts-awr-before-store) (if actual (ts-aw-enable bank 0) 0)))
(ts-factor-compare (ts-awr-no-write-port :score t) (ts-awr-no-write-port :score nil) ts-awr-score-quiet)
(ts-factor-compare (ts-awr-no-write-port :att t) (ts-awr-no-write-port :att nil) ts-awr-att-quiet)
(local (defthmd ts-awr-known-equality
 (equal (svex-eval (m5d-vg-test '=== a b) env) (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
 :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply 4vec-=== 4vec-equiv 4vec-concat bool->vec)))))
(local (defthmd ts-awr-eval-bitand
 (equal (svex-eval (svex-call 'bitand (list a b)) env) (4vec-bitand (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))
(local (defthmd ts-awr-eval-bitor
 (equal (svex-eval (svex-call 'bitor (list a b)) env) (4vec-bitor (svex-eval a env) (svex-eval b env)))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitor))))))
(local (defthmd ts-awr-sites-equality
 (implies (integer-listp pcs)
    (equal (svex-eval (ts-gm-sites pcs) env)
           (if (member-equal (svex-eval (ts-launch-observe :pc) env) pcs) 1 0)))
 :hints (("Goal" :induct (ts-gm-sites pcs) :in-theory (union-theories '(ts-gm-sites integer-listp member-equal
     ts-awr-known-equality ts-awr-eval-bitor ts-row-eval-of-integer endp car-cons cdr-cons (:e 4vec-bitor) (:e integerp) (:e equal))
     (theory 'minimal-theory))))))
(local (defthmd ts-awr-select-true
 (implies (equal (svex-eval en env) 1) (equal (svex-eval (ts-qd-selected en term) env) (svex-eval term env)))
 :hints (("Goal" :in-theory (union-theories '(ts-qd-selected ts-probability-true-guard-selects-the-expression) (theory 'minimal-theory))))))
(local (defthmd ts-awr-quiet-on
 (implies (and (ts-factor-clock-p (ts-krd-pc v) age env) (unsigned-byte-p 7 age) (not (equal age 7)))
    (equal (svex-eval (ts-awr-before-store) env) 1))
 :hints (("Goal" :in-theory (union-theories '(ts-awr-before-store ts-factor-clock-p ts-krd-pc ts-awr-known-equality ts-awr-eval-bitand
    ts-awr-sites-equality ts-product-clock-defined-size-makes-the-test-true m5d-vg-all ts-row-eval-of-integer endp car-cons cdr-cons
    (:e integer-listp) (:e natp) (:e integerp) (:e 4vec-bitand) (:e member-equal) (:e car) (:e cdr) (:e endp) (:e consp) (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-quiet-control
 (implies (and (member-equal bank '(:att :score)) (member-equal plane (ts-ard-planes bank))
   (ts-factor-clock-p (ts-krd-pc v) age env) (unsigned-byte-p 7 age) (not (equal age 7))) (equal (svex-eval (ts-aw-enable bank plane) env) 0))
 :hints (("Goal" :use (ts-awr-quiet-on ts-awr-score-quiet ts-awr-att-quiet)
   :in-theory (union-theories '(ts-awr-no-write-port ts-awr-select-true ts-row-eval-of-integer
     member-equal ts-aw-enable ts-aw-select (:e ts-ard-planes) (:e ts-aw-ram) (:e ts-kcell-arg) car-cons cdr-cons
     (:e car) (:e cdr) (:e consp) (:e natp) (:e integerp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-clock-holds-the-destination
 (implies (and (member-equal bank '(:att :score)) (ts-awr-row-p bank probe) (ts-qn-bits-p pin)
    (ts-factor-clock-p (ts-krd-pc v) age (ts-qn-env pin prior)) (unsigned-byte-p 7 age) (not (equal age 7)))
   (equal (ts-ard-word bank probe (ts-row-state-after prior pin)) (ts-ard-word bank probe prior)))
 :hints (("Goal" :use ((:instance ts-awr-quiet-control (plane 0) (env (ts-qn-env pin prior)))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 0))
   (:instance ts-awr-quiet-control (plane 1) (env (ts-qn-env pin prior)))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 1))
   (:instance ts-awr-quiet-control (plane 2) (env (ts-qn-env pin prior)))
    (:instance ts-awr-a-disabled-score-probability-or-attention-write-preserves-every-word (plane 2)))
   :in-theory (union-theories '(ts-awr-word-from-framed-planes member-equal car-cons cdr-cons (:e member-equal) (:e ts-ard-planes)
        (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-awr-next-index-arithmetic
 (implies (natp i) (and (equal (+ -1 (+ 1 i)) i) (posp (+ 1 i)) (integerp (+ 1 i))))))
(local (defthmd ts-awr-adjacent
 (implies (natp i)
  (equal (ts-factor-rising-env (nth i pins) (nth (1+ i) pins) (ts-mp-state-at i pins prior))
         (ts-mp-env-at (1+ i) pins prior)))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
   :in-theory (union-theories '(ts-mp-env-at ts-factor-rising-env zp natp ts-awr-next-index-arithmetic) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-awr-issue-entry
 (equal (ts-adp-before-issue (nth 0 pins) (nth 1 pins) prior) (ts-mp-state-at 2 pins prior))
 :hints (("Goal" :expand ((ts-mp-state-at 2 pins prior) (ts-mp-state-at 1 pins prior) (ts-mp-state-at 0 pins prior))
  :in-theory (union-theories '(ts-adp-before-issue (:e binary-+) (:e zp)) (theory 'minimal-theory))))))
(local (defthmd ts-awr-first-three-clocks
 (implies (ts-awr-dot-store-p v head col inner ell pins prior)
  (and (ts-qn-bits-p (nth 0 pins)) (ts-factor-clock-p (ts-krd-pc v) 0 (ts-mp-env-at 0 pins prior))
       (ts-qn-bits-p (nth 1 pins)) (ts-factor-clock-p (ts-krd-pc v) 1 (ts-mp-env-at 1 pins prior))
       (ts-qn-bits-p (nth 2 pins)) (ts-factor-clock-p (ts-krd-pc v) 2 (ts-mp-env-at 2 pins prior))))
 :hints (("Goal" :use ((:instance ts-awr-adjacent (i 0)))
   :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(ts-awr-dot-store-p ts-asum-window-p ts-adp-read-p ts-ard-read-p
      ts-ard-clock-p ts-mp-env-at ts-awr-issue-entry (:e zp) (:e binary-+) (:e natp)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-prefix-clock
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (member-equal i '(0 1 2 3 4 5 6)))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p (ts-krd-pc v) i (ts-mp-env-at i pins prior))))
 :hints (("Goal" :use (ts-awr-first-three-clocks) :in-theory (union-theories '(ts-awr-dot-store-p ts-asum-window-p member-equal
     endp car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e endp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-clock-as-state
 (implies (and (natp i) (ts-qn-bits-p (nth i pins)) (ts-awr-row-p bank probe) (member-equal bank '(:att :score))
  (ts-factor-clock-p (ts-krd-pc v) i (ts-mp-env-at i pins prior)) (unsigned-byte-p 7 i) (not (equal i 7)))
  (equal (ts-ard-word bank probe (ts-mp-state-at (1+ i) pins prior)) (ts-ard-word bank probe (ts-mp-state-at i pins prior))))
 :hints (("Goal" :expand ((ts-mp-state-at (1+ i) pins prior))
    :use ((:instance ts-awr-clock-holds-the-destination (age i) (pin (nth i pins)) (prior (ts-mp-state-at i pins prior))))
    :in-theory (union-theories '(ts-mp-env-at ts-awr-next-index-arithmetic natp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-awr-seven-quiet-clocks
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (ts-awr-row-p bank probe) (member-equal bank '(:att :score)))
    (equal (ts-ard-word bank probe (ts-mp-state-at 7 pins prior)) (ts-ard-word bank probe prior)))
 :hints (("Goal" :use ((:instance ts-awr-prefix-clock (i 0)) (:instance ts-awr-clock-as-state (i 0))
    (:instance ts-awr-prefix-clock (i 1)) (:instance ts-awr-clock-as-state (i 1))
    (:instance ts-awr-prefix-clock (i 2)) (:instance ts-awr-clock-as-state (i 2))
    (:instance ts-awr-prefix-clock (i 3)) (:instance ts-awr-clock-as-state (i 3))
    (:instance ts-awr-prefix-clock (i 4)) (:instance ts-awr-clock-as-state (i 4))
    (:instance ts-awr-prefix-clock (i 5)) (:instance ts-awr-clock-as-state (i 5))
    (:instance ts-awr-prefix-clock (i 6)) (:instance ts-awr-clock-as-state (i 6)))
    :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '((:e binary-+) (:e zp) (:e member-equal) (:e natp) (:e unsigned-byte-p) (:e equal))
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-awr-all-eight-attention-clocks-write-only-the-selected-row-and-retain-all-other-destination-words-from-entry
 (let ((bank (if v :att :score)))
 (implies (and (ts-awr-dot-store-p v head col inner ell pins prior) (ts-awr-row-p bank probe))
    (equal (ts-ard-word bank probe (ts-mp-state-at 8 pins prior))
           (if (equal probe (ts-awr-destination v head col inner)) (loghead (if v 56 40) (ts-asum-value v head col inner ell prior))
              (ts-ard-word bank probe prior)))))
 :hints (("Goal" :use (ts-awr-the-completed-dot-product-store-writes-the-correct-score-or-attention-word-and-preserves-the-other-rows
       (:instance ts-awr-seven-quiet-clocks (bank (if v :att :score)))) :cases (v)
   :in-theory (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
