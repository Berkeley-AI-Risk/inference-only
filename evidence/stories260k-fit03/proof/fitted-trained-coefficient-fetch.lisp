; Trace the sixteen banks of the sampled fit03 W10 ROM through the read and hold edges to the issued coefficient.
(in-package "SV")
(include-book "fitted-trained-coefficient-addressing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom-transfer" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Specialize the PROM capture and physical register reasoning to all sixteen banks.
(defconst *ts-wb-banks* '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
(local (defthmd ts-head-weight-part-select-of-four-valued-initializer
  (implies (and (unsigned-byte-p 14 addr)
                (equal (loghead 16384 (4vec->upper image))
                       (loghead 16384 (4vec->lower image))))
           (equal (4vec-part-select addr 1 image)
                  (loghead 1 (logtail addr (loghead 16384 (4vec->lower image))))))
  :hints (("Goal"
           :use ((:instance bitops::logbitp-of-loghead-in-bounds
                            (pos addr) (size 16384) (i (4vec->upper image)))
                 (:instance bitops::logbitp-of-loghead-in-bounds
                            (pos addr) (size 16384) (i (4vec->lower image))))
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                            4vec 2vec-p 2vec->val 2vec 4vec->upper 4vec->lower
                            unsigned-byte-p integer-range-p logbit
                            bitops::loghead-1-of-logtail)
                           (loghead logtail bitops::logbitp-of-loghead-in-bounds (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-eval-part-select-of-initializer
  (implies (and (unsigned-byte-p 14 (svex-eval addr env))
                (equal (loghead 16384 (4vec->upper image))
                       (loghead 16384 (4vec->lower image))))
           (equal (svex-eval (svex-call 'partsel (list addr 1 (svex-quote image))) env)
                  (loghead 1 (logtail (svex-eval addr env) (loghead 16384 (4vec->lower image))))))
  :hints (("Goal" :use ((:instance ts-head-weight-part-select-of-four-valued-initializer
                                   (addr (svex-eval addr env))))
           :in-theory (e/d (svex-eval svexlist-eval svex-apply) ((tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-eval-pack-nonempty
  (implies (consp bits)
           (equal (svex-eval (ts-row-pack-bits bits) env)
                  (4vec-concat 1 (svex-eval (car bits) env)
                                 (svex-eval (ts-row-pack-bits (cdr bits)) env))))
  :hints (("Goal" :expand ((ts-row-pack-bits bits))
           :in-theory (union-theories '(ts-row-eval-constant-width-concat endp (:e natp))
                                      (theory 'minimal-theory))))))

(local (defthmd ts-head-weight-eval-pack-empty
  (implies (equal (len bits) 0)
           (equal (svex-eval (ts-row-pack-bits bits) env) 0))
  :hints (("Goal" :expand ((ts-row-pack-bits bits))
           :in-theory (enable len endp ts-row-eval-of-integer)))))

(local (defthmd ts-head-weight-pack-defined-values
  (implies (and (integerp low) (integerp high))
           (equal (4vec-concat 1 low high) (logapp 1 low high)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 2vec 2vec-p 2vec->val)))))

(local (defthm ts-head-weight-bank-model-word-is-integer
  (integerp (s14-prom-plane-lookup 1 addr images))
  :hints (("Goal" :induct (s14-prom-plane-lookup 1 addr images)
           :in-theory (enable s14-prom-plane-lookup)))
  :rule-classes :type-prescription))

(local (defthmd ts-head-weight-model-lookup-cons
  (implies (integerp address)
           (equal (s14-prom-plane-lookup 1 address (cons image rest))
                  (logapp 1 (loghead 1 (logtail address image))
                            (s14-prom-plane-lookup 1 address rest))))
  :hints (("Goal" :expand ((s14-prom-plane-lookup 1 address (cons image rest)))
           :in-theory (e/d (bitops::logapp-of-loghead)
                           (bitops::loghead-1-of-logtail s14-prom-plane-lookup))
           :do-not-induct t))))

(local (defthmd ts-head-weight-pack-capture-or-hold
  (let ((enable (svex-eval ce env))
        (address (svex-eval addr env)))
    (implies (and (equal (len images) (len old))
                  (bitp enable)
                  (implies (equal enable 1)
                           (and (unsigned-byte-p 14 address) (ts-head-weight-defined-planes-p images))))
             (equal (svex-eval (ts-row-pack-bits (ts-head-weight-capture-bits addr ce images old)) env)
                    (if (equal enable 1)
                        (s14-prom-plane-lookup 1 address (ts-head-weight-decoded-planes images))
                      (svex-eval (ts-row-pack-bits old) env)))))
  :hints (("Goal" :induct (ts-head-weight-capture-bits addr ce images old)
           :in-theory (union-theories '(ts-head-weight-capture-bits ts-head-weight-defined-planes-p
                ts-head-weight-decoded-planes ts-head-weight-eval-pack-nonempty
                ts-head-weight-eval-pack-empty ts-head-weight-model-lookup-cons
                ts-head-weight-eval-part-select-of-initializer ts-row-eval-enabled-expression
                ts-head-weight-pack-defined-values ts-head-weight-bank-model-word-is-integer
                (:e s14-prom-plane-lookup) len endp bitp acl2::unsigned-byte-p-forward-to-nonnegative-integerp
                (:type-prescription acl2::loghead-type) (:type-prescription len)
                (:executable-counterpart ts-row-pack-bits) ts-row-eval-of-integer
                car-cons cdr-cons (:e binary-*) (:e equal) (:e consp))
               (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/1" :expand ((s14-prom-plane-lookup 1 (svex-eval addr env) nil))))))

(local (defthmd ts-wb-clock-has-the-authenticated-bank-update
  (implies (member-equal bank *ts-wb-banks*)
           (let ((images (ts-head-weight-plane-images 10 bank 0)))
             (and (ts-head-weight-defined-planes-p images)
                  (equal (len images) (len (ts-head-weight-bank-bits 10 bank 0)))
                  (equal (ts-head-weight-decoded-planes images) (nth bank *s14-native-w10*))
                  (equal (svex-eval (ts-head-weight-bank-clock bank) env)
                         (svex-eval (ts-head-weight-reference-bank-clock bank) env)))))
  :hints (("Goal" :cases ((equal bank 0) (equal bank 1) (equal bank 2) (equal bank 3) (equal bank 4) (equal bank 5) (equal bank 6) (equal bank 7) (equal bank 8) (equal bank 9) (equal bank 10) (equal bank 11) (equal bank 12) (equal bank 13) (equal bank 14))
           :use ((:instance svex-rewrite-top-correct (x (ts-head-weight-bank-clock bank)))
                 (:instance svex-rewrite-top-correct (x (ts-head-weight-reference-bank-clock bank))))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-head-weight-defined-planes-p)
                (:e ts-head-weight-decoded-planes) (:e ts-head-weight-plane-images) (:e ts-head-weight-bank-bits)
                (:e ts-head-weight-bank-clock) (:e ts-head-weight-reference-bank-clock)
                (:e svex-rewrite-top) (:e nth) (:e len) (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-wb-bank-clock-captures-authenticated-word-or-holds
  (let ((enable (svex-eval (ts-head-weight-read-enable bank) env))
        (address (svex-eval (ts-head-weight-read-address) env)))
    (implies (and (member-equal bank *ts-wb-banks*)
                  (bitp enable) (implies (equal enable 1) (unsigned-byte-p 14 address)))
             (equal (svex-eval (ts-head-weight-bank-clock bank) env)
                    (if (equal enable 1)
                        (s14-prom-plane-lookup 1 address (nth bank *s14-native-w10*))
                      (svex-eval (ts-head-weight-bank-word bank) env)))))
  :hints (("Goal" :use (ts-wb-clock-has-the-authenticated-bank-update
                        (:instance ts-head-weight-pack-capture-or-hold
                                   (addr (ts-head-weight-read-address))
                                   (ce (ts-head-weight-read-enable bank))
                                   (images (ts-head-weight-plane-images 10 bank 0))
                                   (old (ts-head-weight-bank-bits 10 bank 0))))
           :in-theory (union-theories '(ts-head-weight-reference-bank-clock ts-head-weight-bank-word)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-head-weight-eval-register
  (equal (svex-eval (ts-head-weight-old path) env)
         (svex-env-lookup (s14-public-register-key path) env))
  :hints (("Goal" :in-theory (enable ts-head-weight-old svex-eval)))))

(local (defthmd ts-head-weight-register-after-physical-clock
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-weight-path-compatible-p path))
             (equal (svex-eval (ts-head-weight-old path) after)
                    (svex-eval (ts-row-fitted-state-form path) before))))
  :hints (("Goal" :use ((:instance ts-row-state-form-denotes-actual-observed-clock (name path)))
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-state-after
                                        ts-head-weight-path-compatible-p ts-head-weight-eval-register
                                        ts-row-lookup-of-binding
                                        svex-env-lookup-of-append svar-fix-when-svar-p
                                        car-cons cdr-cons (:e cdr) (:e equal) (:e mv-nth))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-head-weight-packed-after-physical-clock
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-weight-paths-compatible-p paths))
             (equal (svex-eval (ts-head-weight-packed-registers paths nil) after)
                    (svex-eval (ts-head-weight-packed-registers paths t) before))))
  :hints (("Goal" :induct (ts-head-weight-paths-compatible-p paths)
           :in-theory (union-theories '(ts-head-weight-paths-compatible-p ts-head-weight-packed-registers
                                        ts-head-weight-register-after-physical-clock
                                        ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer car-cons cdr-cons endp (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors)))))

(local (defthmd ts-wb-bank-binds-the-listed-registers
  (implies (member-equal bank *ts-wb-banks*)
           (let ((paths (ts-head-weight-register-paths 10 bank 0)))
             (and (ts-head-weight-paths-compatible-p paths)
                  (equal (ts-head-weight-packed-registers paths nil) (ts-head-weight-bank-word bank))
                  (equal (ts-head-weight-packed-registers paths t) (ts-head-weight-bank-clock bank)))))
  :hints (("Goal" :cases ((equal bank 0) (equal bank 1) (equal bank 2) (equal bank 3) (equal bank 4) (equal bank 5) (equal bank 6) (equal bank 7) (equal bank 8) (equal bank 9) (equal bank 10) (equal bank 11) (equal bank 12) (equal bank 13) (equal bank 14))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-head-weight-register-paths)
                                        (:e ts-head-weight-paths-compatible-p) (:e ts-head-weight-packed-registers)
                                        (:e ts-head-weight-bank-word) (:e ts-head-weight-bank-clock)
                                        (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-head-weight-selector-binds-the-listed-registers
  (let ((paths (ts-head-weight-register-paths 4 :selector 0)))
    (and (ts-head-weight-paths-compatible-p paths)
         (equal (ts-head-weight-packed-registers paths nil) (ts-head-weight-selector nil))
         (equal (ts-head-weight-packed-registers paths t) (ts-head-weight-selector t))))
  :hints (("Goal" :in-theory (union-theories '((:e ts-head-weight-register-paths)
                                              (:e ts-head-weight-paths-compatible-p)
                                              (:e ts-head-weight-packed-registers)
                                              (:e ts-head-weight-selector) (:e equal))
                                            (theory 'minimal-theory))))))

(defthmd ts-wb-next-edge-observes-bank-and-selector-updates
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (member-equal bank *ts-wb-banks*))
             (and (equal (svex-eval (ts-head-weight-bank-word bank) after)
                         (svex-eval (ts-head-weight-bank-clock bank) before))
                  (equal (svex-eval (ts-head-weight-selector nil) after)
                         (svex-eval (ts-head-weight-selector t) before)))))
  :hints (("Goal" :use (ts-wb-bank-binds-the-listed-registers
                        ts-head-weight-selector-binds-the-listed-registers
                        (:instance ts-head-weight-packed-after-physical-clock
                                   (paths (ts-head-weight-register-paths 10 bank 0)))
                        (:instance ts-head-weight-packed-after-physical-clock
                                   (paths (ts-head-weight-register-paths 4 :selector 0))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

; Map each individual enable to its bit of the checked one-hot mask.
(defun ts-wb-enable-lane (bank)
  (svex-call 'partsel (list bank 1 (ts-head-weight-port-enables))))
(ts-factor-compare (ts-head-weight-read-enable 0) (ts-wb-enable-lane 0) ts-wb-enable-0-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 1) (ts-wb-enable-lane 1) ts-wb-enable-1-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 2) (ts-wb-enable-lane 2) ts-wb-enable-2-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 3) (ts-wb-enable-lane 3) ts-wb-enable-3-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 4) (ts-wb-enable-lane 4) ts-wb-enable-4-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 5) (ts-wb-enable-lane 5) ts-wb-enable-5-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 6) (ts-wb-enable-lane 6) ts-wb-enable-6-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 7) (ts-wb-enable-lane 7) ts-wb-enable-7-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 8) (ts-wb-enable-lane 8) ts-wb-enable-8-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 9) (ts-wb-enable-lane 9) ts-wb-enable-9-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 10) (ts-wb-enable-lane 10) ts-wb-enable-10-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 11) (ts-wb-enable-lane 11) ts-wb-enable-11-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 12) (ts-wb-enable-lane 12) ts-wb-enable-12-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 13) (ts-wb-enable-lane 13) ts-wb-enable-13-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 14) (ts-wb-enable-lane 14) ts-wb-enable-14-is-its-packed-lane)
(ts-factor-compare (ts-head-weight-read-enable 15) (ts-wb-enable-lane 15) ts-wb-enable-15-is-its-packed-lane)

(local (defthmd ts-wb-all-enable-pins-are-their-packed-lanes
 (implies (member-equal bank *ts-wb-banks*)
   (equal (svex-eval (ts-head-weight-read-enable bank) env) (svex-eval (ts-wb-enable-lane bank) env)))
 :hints (("Goal" :use (ts-wb-enable-0-is-its-packed-lane ts-wb-enable-1-is-its-packed-lane ts-wb-enable-2-is-its-packed-lane ts-wb-enable-3-is-its-packed-lane ts-wb-enable-4-is-its-packed-lane ts-wb-enable-5-is-its-packed-lane ts-wb-enable-6-is-its-packed-lane ts-wb-enable-7-is-its-packed-lane ts-wb-enable-8-is-its-packed-lane ts-wb-enable-9-is-its-packed-lane ts-wb-enable-10-is-its-packed-lane ts-wb-enable-11-is-its-packed-lane ts-wb-enable-12-is-its-packed-lane ts-wb-enable-13-is-its-packed-lane ts-wb-enable-14-is-its-packed-lane ts-wb-enable-15-is-its-packed-lane)
   :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wb-numeric-part-select-form
 (implies (natp bank)
   (equal (svex-eval (svex-call 'partsel (list bank 1 x)) env)
          (4vec-part-select bank 1 (svex-eval x env))))
 :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-part-select))))))
(local (defthmd ts-wb-numeric-lane
 (implies (natp bank)
   (equal (svex-eval (ts-wb-enable-lane bank) env)
      (4vec-part-select bank 1 (svex-eval (ts-head-weight-port-enables) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-wb-enable-lane ts-wb-numeric-part-select-form) (theory 'minimal-theory))))))
(local (defthmd ts-wb-bank-mode
 (implies (member-equal bank *ts-wb-banks*)
   (and (natp bank) (equal (4vec-part-select bank 1 (ash 1 bank)) 1) (equal (4vec-part-select bank 1 0) 0)))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e car) (:e cdr) (:e consp) (:e equal)
         (:e ash) (:e 4vec-part-select) (:e natp)) (theory 'minimal-theory))))))
(local (fgl::def-fgl-thm ts-wb-four-bits-name-a-fitted-bank
 (and (member-equal (loghead 4 x) *ts-wb-banks*) (unsigned-byte-p 14 (loghead 14 x))) :rule-classes nil))
(defun ts-wb-bank (index) (loghead 4 (logtail 14 index)))
(defun ts-wb-model-bits (index)
 (s14-prom-plane-lookup 1 (loghead 14 index) (nth (ts-wb-bank index) *s14-native-w10*)))
(local (defthmd ts-wb-selected-bank-is-in-range
 (and (member-equal (ts-wb-bank index) *ts-wb-banks*) (unsigned-byte-p 14 (loghead 14 index)))
 :hints (("Goal" :use ((:instance ts-wb-four-bits-name-a-fitted-bank (x (logtail 14 index)))
                       (:instance ts-wb-four-bits-name-a-fitted-bank (x index)))
   :in-theory (union-theories '(ts-wb-bank) (theory 'minimal-theory))))))
(defthmd ts-wb-read-updates-the-selected-bank-from-the-authenticated-image
 (let* ((index (ts-wr-model-address pc env)) (bank (ts-wb-bank index)))
 (implies (and (member-equal pc *ts-mw-sites*) (ts-wr-coordinates-p pc env) (ts-factor-clock-p pc 0 env))
    (and (equal (svex-eval (ts-head-weight-selector t) env) bank)
         (equal (svex-eval (ts-head-weight-read-enable bank) env) 1)
         (equal (svex-eval (ts-head-weight-bank-clock bank) env) (ts-wb-model-bits index)))))
 :hints (("Goal" :use (ts-wr-every-projection-reads-the-low-address-and-one-hot-bank-of-its-reference-coefficient
        (:instance ts-wb-selected-bank-is-in-range (index (ts-wr-model-address pc env)))
        (:instance ts-wb-all-enable-pins-are-their-packed-lanes (bank (ts-wb-bank (ts-wr-model-address pc env))))
        (:instance ts-wb-bank-mode (bank (ts-wb-bank (ts-wr-model-address pc env))))
        (:instance ts-wb-numeric-lane (bank (ts-wb-bank (ts-wr-model-address pc env))))
        (:instance ts-wb-bank-clock-captures-authenticated-word-or-holds (bank (ts-wb-bank (ts-wr-model-address pc env)))))
    :in-theory (union-theories '(ts-wb-bank ts-wb-model-bits (:e bitp) (:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
(defthmd ts-wb-the-following-clock-preserves-all-sixteen-registered-words
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 1 env) (member-equal bank *ts-wb-banks*))
    (and (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env))
         (equal (svex-eval (ts-head-weight-read-enable bank) env) 0)
         (equal (svex-eval (ts-head-weight-bank-clock bank) env) (svex-eval (ts-head-weight-bank-word bank) env))))
 :hints (("Goal" :use (ts-wr-the-clock-after-each-weight-read-holds-the-bank-selector-and-disables-all-rom-reads
           ts-wb-all-enable-pins-are-their-packed-lanes ts-wb-bank-mode ts-wb-numeric-lane
           ts-wb-bank-clock-captures-authenticated-word-or-holds)
   :in-theory (union-theories '((:e bitp) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

; Interpret the signed ROM word in the original fixed-point model.
(local (defthmd ts-head-weight-model-bits-fit-the-number-of-planes
  (unsigned-byte-p (len images) (s14-prom-plane-lookup 1 addr images))
  :hints (("Goal" :induct (s14-prom-plane-lookup 1 addr images)
           :in-theory (e/d (s14-prom-plane-lookup bitops::unsigned-byte-p-of-logapp)
                           (logapp logtail (tau-system)))))))

(local (defthmd ts-wb-bank-has-ten-weight-planes
 (implies (member-equal bank *ts-wb-banks*) (equal (len (nth bank *s14-native-w10*)) 10))
 :hints (("Goal" :in-theory (union-theories '(member-equal car-cons cdr-cons (:e nth) (:e len) (:e cdr) (:e car) (:e consp) (:e equal))
                       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wb-model-bits-fit
 (unsigned-byte-p 10 (ts-wb-model-bits index))
 :hints (("Goal" :use (ts-wb-selected-bank-is-in-range
    (:instance ts-wb-bank-has-ten-weight-planes (bank (ts-wb-bank index)))
    (:instance ts-head-weight-model-bits-fit-the-number-of-planes (addr (loghead 14 index)) (images (nth (ts-wb-bank index) *s14-native-w10*))))
   :in-theory (union-theories '(ts-wb-model-bits) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (fgl::def-fgl-thm ts-wb-a-legal-index-uses-only-four-bank-bits
 (implies (unsigned-byte-p 18 index) (equal (loghead 4 (logtail 14 index)) (logtail 14 index)))
 :rule-classes nil))
(defun ts-wb-tensor-address (pc env)
 (list :rom (ts-wr-role pc) (if (equal pc 99) 0 (svex-eval (ts-launch-observe :layer) env))
       (svex-eval (ts-gain-row) env) (svex-eval (ts-launch-observe :column) env)))
(local (defthmd ts-wb-address-is-the-flat-model-index
 (equal (ts-wr-model-address pc env) (s14-flat-address (ts-wb-tensor-address pc env)))
 :hints (("Goal" :in-theory (union-theories '(ts-wr-model-address ts-wb-tensor-address) (theory 'minimal-theory))))))
(local (defthmd ts-wb-indexed-bits-are-the-canonical-coefficient
 (implies (and (unsigned-byte-p 18 index) (< index 260032))
   (equal (logext 10 (ts-wb-model-bits index)) (nth index (s14-fixed-weight-words))))
 :hints (("Goal" :use (ts-wb-a-legal-index-uses-only-four-bank-bits (:instance s14-every-immutable-bank-word (wa index)))
   :in-theory (union-theories '(ts-wb-model-bits ts-wb-bank s14-weight-value unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wb-list-of-all-fixed-weights
 (equal (s14-fixed-weight-words) (acl2::s14-flat-canonical-weights))))
(defthmd ts-wb-the-selected-rom-word-is-the-original-tensor-read
 (let ((addr (ts-wb-tensor-address pc env)) (index (ts-wr-model-address pc env)))
 (implies (acl2::s14-model-index-p addr acl2::*s14-learned-dimensions*)
    (equal (logext 10 (ts-wb-model-bits index)) (acl2::tp-read addr ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use ((:instance s14-native-weight-and-rotary-flat-address-is-the-logical-index (addr (ts-wb-tensor-address pc env)))
       (:instance ts-wb-indexed-bits-are-the-canonical-coefficient (index (ts-wr-model-address pc env)))
       (:instance acl2::s14-trained-weights-rotary-and-exponential-flat-words-are-exactly-m1-tensor-reads
          (acl2::addr (ts-wb-tensor-address pc env)) (acl2::ram ram) (acl2::tape tape)))
   :in-theory (union-theories '(ts-wb-address-is-the-flat-model-index ts-wb-list-of-all-fixed-weights) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))

; Compose the read and hold edges before operand issue.
(local (defthmd ts-wb-one-fitted-edge-transports-selected-word-and-bank
 (let ((before (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior)))
  (implies (and (ts-qn-bits-p p) (member-equal bank *ts-wb-banks*))
    (and (equal (svex-eval (ts-head-weight-bank-word bank) after)
                (svex-eval (ts-head-weight-bank-clock bank) before))
         (equal (svex-eval (ts-head-weight-selector nil) after)
                (svex-eval (ts-head-weight-selector t) before)))))
 :hints (("Goal" :use ((:instance ts-wb-next-edge-observes-bank-and-selector-updates
               (rst (car p)) (rx (cadr p)) (next-rst (car q)) (next-rx (cadr q))))
   :in-theory (union-theories '(ts-qn-env ts-qn-bits-p ts-factor-rising-env ts-head-clock-state-after-uses-the-two-pin-bits)
       (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wb-after-the-read-edge-the-live-bank-and-its-word-are-the-requested-coefficient
 (let* ((before (ts-qn-env p prior)) (after (ts-factor-rising-env p q prior))
        (index (ts-wr-model-address pc before)) (bank (ts-wb-bank index)))
 (implies (and (ts-qn-bits-p p) (member-equal pc *ts-mw-sites*)
          (ts-wr-coordinates-p pc before) (ts-factor-clock-p pc 0 before))
   (and (equal (svex-eval (ts-head-weight-bank-word bank) after) (ts-wb-model-bits index))
        (equal (svex-eval (ts-head-weight-selector nil) after) bank))))
 :hints (("Goal" :use ((:instance ts-wb-one-fitted-edge-transports-selected-word-and-bank
      (bank (ts-wb-bank (ts-wr-model-address pc (ts-qn-env p prior)))))
      (:instance ts-wb-selected-bank-is-in-range (index (ts-wr-model-address pc (ts-qn-env p prior))))
      (:instance ts-wb-read-updates-the-selected-bank-from-the-authenticated-image (env (ts-qn-env p prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(local (defthmd ts-wb-after-the-hold-edge-the-bank-and-its-contents-still-match-the-read
 (let* ((before (ts-qn-env q prior)) (after (ts-factor-rising-env q r prior)))
 (implies (and (ts-qn-bits-p q) (member-equal pc *ts-mw-sites*) (member-equal bank *ts-wb-banks*) (ts-factor-clock-p pc 1 before))
   (and (equal (svex-eval (ts-head-weight-bank-word bank) after) (svex-eval (ts-head-weight-bank-word bank) before))
        (equal (svex-eval (ts-head-weight-selector nil) after) (svex-eval (ts-head-weight-selector nil) before)))))
 :hints (("Goal" :use ((:instance ts-wb-one-fitted-edge-transports-selected-word-and-bank (p q) (q r))
             (:instance ts-wb-the-following-clock-preserves-all-sixteen-registered-words (env (ts-qn-env q prior))))
   :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-wb-all-eight-weighted-instructions-deliver-the-original-tensor-coefficient-at-issue
 (let* ((read (ts-qn-env p prior)) (held (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))) (addr (ts-wb-tensor-address pc read))
        (actual (svex-eval (ts-head-arithmetic-field :weight) issue)))
  (implies (and (member-equal pc *ts-mw-sites*) (ts-qn-bits-p p) (ts-qn-bits-p q)
          (ts-wr-coordinates-p pc read) (ts-factor-clock-p pc 0 read) (ts-factor-clock-p pc 1 held)
          (acl2::s14-model-index-p addr acl2::*s14-learned-dimensions*))
    (and (unsigned-byte-p 10 actual)
         (equal actual (ts-wb-model-bits (ts-wr-model-address pc read)))
         (equal (logext 10 actual) (acl2::tp-read addr ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (ts-wb-after-the-read-edge-the-live-bank-and-its-word-are-the-requested-coefficient
      (:instance ts-wb-after-the-hold-edge-the-bank-and-its-contents-still-match-the-read
           (prior (ts-row-state-after prior p)) (bank (ts-wb-bank (ts-wr-model-address pc (ts-qn-env p prior)))))
      (:instance ts-wb-selected-bank-is-in-range (index (ts-wr-model-address pc (ts-qn-env p prior))))
      (:instance ts-wb-model-bits-fit (index (ts-wr-model-address pc (ts-qn-env p prior))))
      (:instance ts-wr-any-of-the-sixteen-selected-rom-banks-supplies-the-actual-multiplier-weight
         (bank (ts-wb-bank (ts-wr-model-address pc (ts-qn-env p prior)))) (env (ts-factor-rising-env q r (ts-row-state-after prior p))))
      (:instance ts-wb-the-selected-rom-word-is-the-original-tensor-read (env (ts-qn-env p prior))))
   :in-theory (union-theories '(ts-factor-rising-env) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
