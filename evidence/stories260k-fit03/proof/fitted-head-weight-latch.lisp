(in-package "SV")
(include-book "fitted-head-weight"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-head-weight-plane-image (bank plane)
  (let ((select (cadr (svex-call->args (ts-head-weight-choice bank plane)))))
    (svex-quote->val (caddr (svex-call->args select)))))

(defun ts-head-weight-plane-images (count bank plane)
  (if (zp count) nil
    (cons (ts-head-weight-plane-image bank plane)
          (ts-head-weight-plane-images (1- count) bank (1+ plane)))))

(defun ts-head-weight-defined-planes-p (images)
  (if (endp images) t
    (and (equal (loghead 16384 (4vec->upper (car images)))
                (loghead 16384 (4vec->lower (car images))))
         (ts-head-weight-defined-planes-p (cdr images)))))

(defun ts-head-weight-decoded-planes (images)
  (if (endp images) nil
    (cons (loghead 16384 (4vec->lower (car images)))
          (ts-head-weight-decoded-planes (cdr images)))))

(defun ts-head-weight-capture-bits (addr ce images old)
  (if (endp images) nil
    (cons (svex-call '?* (list ce (svex-call 'partsel (list addr 1 (svex-quote (car images)))) (car old)))
          (ts-head-weight-capture-bits addr ce (cdr images) (cdr old)))))

(defun ts-head-weight-reference-bank-clock (bank)
  (ts-row-pack-bits (ts-head-weight-capture-bits (ts-head-weight-read-address)
                      (ts-head-weight-read-enable bank) (ts-head-weight-plane-images 10 bank 0)
                      (ts-head-weight-bank-bits 10 bank 0))))

(defun ts-head-weight-bank-update-bits (count bank plane)
  (if (zp count) nil
    (cons (ts-head-weight-plane-next bank plane)
          (ts-head-weight-bank-update-bits (1- count) bank (1+ plane)))))

(defun ts-head-weight-bank-clock (bank)
  (ts-row-pack-bits (ts-head-weight-bank-update-bits 10 bank 0)))

(defun ts-head-weight-bank-layout-matches-p (bank)
  (let ((images (ts-head-weight-plane-images 10 bank 0)))
    (and (ts-head-weight-defined-planes-p images)
         (equal (ts-head-weight-decoded-planes images) (nth bank *s14-native-w10*))
         (equal (svex-rewrite-top (ts-head-weight-bank-clock bank))
                (svex-rewrite-top (ts-head-weight-reference-bank-clock bank))))))

(assert-event (and (ts-head-weight-bank-layout-matches-p 0)
                   (ts-head-weight-bank-layout-matches-p 1)))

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

(local (defthmd ts-head-weight-clock-has-the-authenticated-bank-update
  (implies (member-equal bank '(0 1))
           (let ((images (ts-head-weight-plane-images 10 bank 0)))
             (and (ts-head-weight-defined-planes-p images)
                  (equal (len images) (len (ts-head-weight-bank-bits 10 bank 0)))
                  (equal (ts-head-weight-decoded-planes images) (nth bank *s14-native-w10*))
                  (equal (svex-eval (ts-head-weight-bank-clock bank) env)
                         (svex-eval (ts-head-weight-reference-bank-clock bank) env)))))
  :hints (("Goal" :cases ((equal bank 0))
           :use ((:instance svex-rewrite-top-correct (x (ts-head-weight-bank-clock bank)))
                 (:instance svex-rewrite-top-correct (x (ts-head-weight-reference-bank-clock bank))))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-head-weight-defined-planes-p)
                (:e ts-head-weight-decoded-planes) (:e ts-head-weight-plane-images) (:e ts-head-weight-bank-bits)
                (:e ts-head-weight-bank-clock) (:e ts-head-weight-reference-bank-clock)
                (:e svex-rewrite-top) (:e nth) (:e len) (:e equal) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-head-weight-bank-clock-captures-authenticated-word-or-holds
  (let ((enable (svex-eval (ts-head-weight-read-enable bank) env))
        (address (svex-eval (ts-head-weight-read-address) env)))
    (implies (and (member-equal bank '(0 1))
                  (bitp enable) (implies (equal enable 1) (unsigned-byte-p 14 address)))
             (equal (svex-eval (ts-head-weight-bank-clock bank) env)
                    (if (equal enable 1)
                        (s14-prom-plane-lookup 1 address (nth bank *s14-native-w10*))
                      (svex-eval (ts-head-weight-bank-word bank) env)))))
  :hints (("Goal" :use (ts-head-weight-clock-has-the-authenticated-bank-update
                        (:instance ts-head-weight-pack-capture-or-hold
                                   (addr (ts-head-weight-read-address))
                                   (ce (ts-head-weight-read-enable bank))
                                   (images (ts-head-weight-plane-images 10 bank 0))
                                   (old (ts-head-weight-bank-bits 10 bank 0))))
           :in-theory (union-theories '(ts-head-weight-reference-bank-clock ts-head-weight-bank-word)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-weight-reference-bank-enable (bank)
  (svex-call '?* (list (ts-head-weight-age-zero)
                       (svex-call '?* (list (svex-call '=== (list (ts-head-weight-row-bank) bank)) 1 0))
                       0)))

(ts-head-clock-check (ts-head-weight-read-enable 0)
                     (ts-head-weight-reference-bank-enable 0)
                     ts-head-weight-bank-zero-has-the-fitted-enable)

(ts-head-clock-check (ts-head-weight-read-enable 1)
                     (ts-head-weight-reference-bank-enable 1)
                     ts-head-weight-bank-one-has-the-fitted-enable)

(local (defthmd ts-head-weight-actual-bank-enable
  (implies (and (ts-head-clock-live-mac-p env) (member-equal bank '(0 1)))
           (equal (svex-eval (ts-head-weight-read-enable bank) env)
                  (if (and (equal (svex-eval (ts-head-clock-field :age) env) 0)
                           (equal (svex-eval (ts-head-weight-row-bank) env) bank))
                      1 0)))
  :hints (("Goal" :cases ((equal bank 0))
           :use (ts-head-weight-bank-zero-has-the-fitted-enable ts-head-weight-bank-one-has-the-fitted-enable)
           :in-theory (union-theories '(member-equal (:e member-equal) (:e integerp) (:e equal)
                                        ts-head-weight-age-zero ts-head-weight-reference-bank-enable
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                        ts-row-eval-of-integer)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defun ts-head-weight-register-paths (count bank bit)
  (if (zp count) nil
    (cons (if (eq bank :selector) (ts-head-weight-selector-path bit)
            (ts-head-weight-plane-path bank bit))
          (ts-head-weight-register-paths (1- count) bank (1+ bit)))))

(defun ts-head-weight-packed-registers (paths next)
  (if (endp paths) 0
    (svex-call 'concat (list 1 (if next (ts-row-fitted-state-form (car paths))
                               (ts-head-weight-old (car paths)))
                             (ts-head-weight-packed-registers (cdr paths) next)))))

(defun ts-head-weight-path-compatible-p (path)
  (let ((key (s14-public-register-key path)))
    (and (svar-p key)
         (not (equal key "service_rst_n"))
         (not (equal key "uart_rx_d"))
         (not (svex-env-boundp key (caddr (ts-machine-tables)))))))

(defun ts-head-weight-paths-compatible-p (paths)
  (if (endp paths) t
    (and (ts-head-weight-path-compatible-p (car paths))
         (ts-head-weight-paths-compatible-p (cdr paths)))))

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

(local (defthmd ts-head-weight-bank-binds-the-listed-registers
  (implies (member-equal bank '(0 1))
           (let ((paths (ts-head-weight-register-paths 10 bank 0)))
             (and (ts-head-weight-paths-compatible-p paths)
                  (equal (ts-head-weight-packed-registers paths nil) (ts-head-weight-bank-word bank))
                  (equal (ts-head-weight-packed-registers paths t) (ts-head-weight-bank-clock bank)))))
  :hints (("Goal" :cases ((equal bank 0))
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

(defthmd ts-head-weight-next-edge-observes-bank-and-selector-updates
  (let ((before (ts-row-edge-env rst rx prior))
        (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (member-equal bank '(0 1)))
             (and (equal (svex-eval (ts-head-weight-bank-word bank) after)
                         (svex-eval (ts-head-weight-bank-clock bank) before))
                  (equal (svex-eval (ts-head-weight-selector nil) after)
                         (svex-eval (ts-head-weight-selector t) before)))))
  :hints (("Goal" :use (ts-head-weight-bank-binds-the-listed-registers
                        ts-head-weight-selector-binds-the-listed-registers
                        (:instance ts-head-weight-packed-after-physical-clock
                                   (paths (ts-head-weight-register-paths 10 bank 0)))
                        (:instance ts-head-weight-packed-after-physical-clock
                                   (paths (ts-head-weight-register-paths 4 :selector 0))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-head-weight-model-index (env)
  (logapp 6 (svex-eval (ts-head-clock-field :column) env)
            (svex-eval (ts-head-clock-field :row) env)))

(local (defthmd ts-head-weight-concat-integer-operands
  (implies (and (natp width) (integerp low) (integerp high))
           (equal (4vec-concat width low high) (logapp width low high)))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec 2vec 2vec-p 2vec->val)))))

(local (defthmd ts-head-weight-eval-limit
  (implies (and (natp width) (integerp (svex-eval word env)))
           (equal (svex-eval (s14-public-limit-term width word) env)
                  (loghead width (svex-eval word env))))
  :hints (("Goal" :in-theory (union-theories '(s14-public-limit-term ts-row-eval-constant-width-concat
                    ts-head-weight-concat-integer-operands ts-row-eval-of-integer bitops::logapp-of-j-0
                    (:e integerp))
                   (theory 'minimal-theory))))))

(local (defthmd ts-head-weight-numeric-bank-bit
  (implies (unsigned-byte-p 9 row)
           (equal (4vec-part-select 8 1 row) (logtail 8 row)))
  :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-logtail
                                    (size1 1) (size 8) (i row)))
           :in-theory
           (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core 4vec-concat
                 4vec 2vec 2vec->val 2vec-p bitops::unsigned-byte-p-of-logtail)
                (loghead logtail bitops::loghead-1-of-logtail bitops::unsigned-byte-p-of-logtail (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-eval-numeric-bank-bit
  (implies (unsigned-byte-p 9 (svex-eval row env))
           (equal (svex-eval (svex-call 'partsel (list 8 1 row)) env) (logtail 8 (svex-eval row env))))
  :hints (("Goal" :use ((:instance ts-head-weight-numeric-bank-bit (row (svex-eval row env))))
           :in-theory (e/d (svex-eval svexlist-eval svex-apply) ((tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-row-bank-number
  (let ((row (svex-eval (ts-head-clock-field :row) env)))
    (implies (unsigned-byte-p 9 row)
             (equal (svex-eval (ts-head-weight-row-bank) env) (logtail 8 row))))
  :hints (("Goal" :use ((:instance ts-head-weight-eval-numeric-bank-bit
                                    (row (ts-head-clock-field :row))))
           :in-theory (union-theories '(ts-head-weight-row-bank) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-head-weight-live-index-fits-two-banks
  (implies (ts-head-clock-live-mac-p env)
           (and (unsigned-byte-p 15 (ts-head-weight-model-index env))
                (unsigned-byte-p 14 (loghead 14 (ts-head-weight-model-index env)))
                (bitp (logtail 14 (ts-head-weight-model-index env)))
                (equal (svex-eval (ts-head-weight-row-bank) env)
                       (logtail 14 (ts-head-weight-model-index env)))))
  :hints (("Goal" :use (ts-head-weight-row-bank-number)
           :in-theory (e/d (ts-head-weight-model-index ts-head-clock-live-mac-p
                             bitops::unsigned-byte-p-of-logapp bitops::unsigned-byte-p-of-logtail
                             bitops::logtail-of-logapp-1 bitops::logtail-of-logapp-2
                             acl2::bitp-loghead-1)
                            (ts-head-clock-field ts-head-clock-control-word ts-head-weight-row-bank
                             unsigned-byte-p loghead logtail logapp (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-reference-read-address-is-the-low-index
  (implies (and (ts-head-clock-live-mac-p env)
                (equal (svex-eval (ts-head-clock-field :age) env) 0))
           (equal (svex-eval (ts-head-weight-read-address) env)
                  (loghead 14 (ts-head-weight-model-index env))))
  :hints (("Goal" :use (ts-head-weight-age-zero-uses-the-tied-embedding-offset)
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-head-weight-age-zero
                       ts-head-weight-reference-address ts-head-weight-gated-address ts-head-weight-model-index
                       ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                       ts-row-eval-constant-width-concat ts-head-weight-eval-limit
                       ts-head-weight-concat-integer-operands bitops::loghead-of-logapp-2
                       bitops::unsigned-byte-p-of-loghead (:type-prescription acl2::loghead-type)
                       acl2::unsigned-byte-p-forward-to-nonnegative-integerp
                       member-equal (:e member-equal) (:e natp) (:e equal) (:e nfix) (:e integerp) (:e binary-+) (:e <))
                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defun ts-head-weight-model-bits (index)
  (s14-prom-plane-lookup 1 (loghead 14 index) (nth (logtail 14 index) *s14-native-w10*)))

(local (defthmd ts-head-weight-model-bits-fit-the-number-of-planes
  (unsigned-byte-p (len images) (s14-prom-plane-lookup 1 addr images))
  :hints (("Goal" :induct (s14-prom-plane-lookup 1 addr images)
           :in-theory (e/d (s14-prom-plane-lookup bitops::unsigned-byte-p-of-logapp)
                           (logapp logtail (tau-system)))))))

(local (defthmd ts-head-weight-model-bank-has-ten-planes
  (implies (bitp bank)
           (equal (len (nth bank *s14-native-w10*)) 10))
  :hints (("Goal" :cases ((equal bank 0))
           :in-theory (union-theories '(bitp (:e bitp) (:e nth) (:e len) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-head-weight-model-index-selects-one-of-two-banks
  (implies (unsigned-byte-p 15 index)
           (bitp (logtail 14 index)))
  :hints (("Goal" :use ((:instance bitops::unsigned-byte-p-of-logtail (size1 1) (size 14) (i index)))
           :in-theory (e/d (fty::bitp-when-unsigned-byte-p-1)
                           (bitops::unsigned-byte-p-of-logtail (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-head-weight-model-bits-are-the-authenticated-w10
  (implies (unsigned-byte-p 15 index)
           (and (unsigned-byte-p 10 (ts-head-weight-model-bits index))
                (equal (logext 10 (ts-head-weight-model-bits index))
                       (nth index (s14-fixed-weight-words)))))
  :hints (("Goal" :use ((:instance s14-every-immutable-bank-word (wa index))
                        (:instance ts-head-weight-model-bank-has-ten-planes (bank (logtail 14 index)))
                        (:instance ts-head-weight-model-bits-fit-the-number-of-planes
                                   (addr (loghead 14 index))
                                   (images (nth (logtail 14 index) *s14-native-w10*))))
           :in-theory (union-theories '(ts-head-weight-model-bits s14-weight-value
                    ts-head-weight-model-index-selects-one-of-two-banks
                    unsigned-byte-p integer-range-p natp (:e expt) (:e equal))
                   (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-head-weight-live-edge-loads-or-holds-the-model-coefficient
  (let* ((before (ts-row-edge-env rst rx prior))
         (after (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (age (svex-eval (ts-head-clock-field :age) before))
         (index (ts-head-weight-model-index before)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p before)
                  (bitp bank) (implies (equal age 0) (equal bank (logtail 14 index))))
             (and (equal (svex-eval (ts-head-weight-bank-word bank) after)
                         (if (equal age 0) (ts-head-weight-model-bits index)
                           (svex-eval (ts-head-weight-bank-word bank) before)))
                  (equal (svex-eval (ts-head-weight-selector nil) after)
                         (if (equal age 0) (logtail 14 index)
                           (svex-eval (ts-head-weight-selector nil) before))))))
  :hints (("Goal" :use (ts-head-weight-next-edge-observes-bank-and-selector-updates
                        (:instance ts-head-weight-bank-clock-captures-authenticated-word-or-holds
                                   (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-weight-actual-bank-enable (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-weight-reference-read-address-is-the-low-index
                                   (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-weight-live-index-fits-two-banks (env (ts-row-edge-env rst rx prior)))
                        (:instance ts-head-weight-bank-register-captures-and-holds-the-selection
                                   (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(bitp member-equal (:e member-equal) (:e bitp) (:e equal)
                    ts-head-weight-model-bits ts-head-weight-reference-selector ts-head-weight-age-zero
                    ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux)
                   (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-weight-model-coefficient-reaches-the-actual-age-two-multiplier
  (let* ((post-read (ts-row-state-after prior (list rst0 rx0)))
         (post-hold (ts-row-state-after post-read (list rst1 rx1)))
         (read (ts-row-edge-env rst0 rx0 prior))
         (hold (ts-row-edge-env rst1 rx1 post-read))
         (issue (ts-row-edge-env rst2 rx2 post-hold))
         (index (ts-head-weight-model-index read)))
    (implies (and (bitp rst0) (bitp rx0) (bitp rst1) (bitp rx1)
                  (ts-head-clock-live-mac-p read) (ts-head-clock-live-mac-p hold)
                  (ts-head-clock-live-mac-p issue)
                  (equal (svex-eval (ts-head-clock-field :age) read) 0))
             (and (equal (svex-eval (ts-head-clock-field :age) issue) 2)
                  (equal (svex-eval (ts-head-arithmetic-field :weight) issue)
                         (ts-head-weight-model-bits index))
                  (unsigned-byte-p 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
                  (equal (logext 10 (svex-eval (ts-head-arithmetic-field :weight) issue))
                         (nth index (s14-fixed-weight-words))))))
  :hints (("Goal"
           :use ((:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (field :age) (rst rst0) (rx rx0) (next-rst rst1) (next-rx rx1))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (field :age) (rst rst1) (rx rx1) (next-rst rst2) (next-rx rx2)
                            (prior (ts-row-state-after prior (list rst0 rx0))))
                 (:instance ts-head-weight-live-index-fits-two-banks (env (ts-row-edge-env rst0 rx0 prior)))
                 (:instance ts-head-weight-model-bits-are-the-authenticated-w10
                            (index (ts-head-weight-model-index (ts-row-edge-env rst0 rx0 prior))))
                 (:instance ts-head-weight-live-edge-loads-or-holds-the-model-coefficient
                            (rst rst0) (rx rx0) (next-rst rst1) (next-rx rx1)
                            (bank (logtail 14 (ts-head-weight-model-index (ts-row-edge-env rst0 rx0 prior)))))
                 (:instance ts-head-weight-live-edge-loads-or-holds-the-model-coefficient
                            (rst rst1) (rx rx1) (next-rst rst2) (next-rx rx2)
                            (prior (ts-row-state-after prior (list rst0 rx0)))
                            (bank (logtail 14 (ts-head-weight-model-index (ts-row-edge-env rst0 rx0 prior)))))
                 (:instance ts-head-weight-multiplier-retains-the-selected-physical-word
                            (env (ts-row-edge-env rst2 rx2
                                      (ts-row-state-after (ts-row-state-after prior (list rst0 rx0)) (list rst1 rx1))))
                            (bank (logtail 14 (ts-head-weight-model-index (ts-row-edge-env rst0 rx0 prior))))))
           :in-theory (union-theories '(ts-head-clock-model-next bitp member-equal
                    (:e member-equal) (:e equal) (:e bitp) (:e loghead) (:e binary-+))
                   (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
