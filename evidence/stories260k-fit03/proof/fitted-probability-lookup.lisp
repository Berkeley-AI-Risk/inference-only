(in-package "SV")
(include-book "fitted-probability-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-row-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Evaluate each registered bank at the physical lookup address.
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd ts-probability-payload-uses-the-read-lanes-unless-reset
  (implies (bitp (svex-eval reset env))
           (equal (svex-eval (ts-probability-payload-bits n bit base ce reset image old) env)
                  (if (equal (svex-eval reset env) 1) 0
                    (svex-eval (ts-row-read-lanes n bit base ce image old) env))))
  :hints (("Goal" :induct (ts-probability-payload-bits n bit base ce reset image old)
           :in-theory (e/d (ts-probability-payload-bits ts-row-read-lanes ts-row-eval-enabled-expression
                             ts-row-eval-concat-one-lane ts-row-eval-of-integer)
                            (ts-row-bit-address svex-eval svex-eval-of-svex-call svex-eval-when-fncall)))))

(defthmd ts-probability-first-nibble-is-independent-of-upper-register
  (equal (4vec-part-select 0 4 (4vec-concat 32 (4vec-concat 4 low high) 0))
         (4vec-zero-ext 4 low))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                    2vec-p 2vec->val))))

(defthmd ts-probability-leading-nibble-of-packed-word
  (equal (4vec-part-select 0 4 (4vec-concat 4 low high))
         (4vec-zero-ext 4 low))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                    2vec-p 2vec->val))))

(defthmd ts-probability-quoted-image-evaluates-to-the-numerical-vector
  (equal (svex-eval (svex-quote (4vec-concat 16384 vector (4vec-x))) env)
         (4vec-concat 16384 vector (4vec-x)))
  :hints (("Goal" :in-theory (enable svex-eval))))

(defthmd ts-probability-bank-low-is-its-payload-expression
  (let* ((base (svex-call 'concat (list 2 0 (ts-probability-address-form bank))))
         (ce (ts-probability-contact bank "CE" nil))
         (reset (ts-probability-contact bank "RESET" nil))
         (image (svex-quote (4vec-concat 16384 (ts-probability-image bank) (4vec-x))))
         (old (svex-var (s14-public-register-key (ts-probability-path bank "bp_reg_sync")))))
    (equal (4vec-part-select 0 4 (svex-eval (ts-probability-bank-expected bank) env))
           (4vec-zero-ext 4 (svex-eval (ts-probability-payload-bits 4 0 base ce reset image old) env))))
  :hints (("Goal" :in-theory (e/d (ts-probability-bank-expected
                                   ts-row-eval-constant-width-concat svex-rewrite-top-correct
                                   ts-probability-first-nibble-is-independent-of-upper-register
                                   ts-probability-leading-nibble-of-packed-word ts-row-eval-of-integer)
                                  (ts-probability-image ts-probability-address-form ts-probability-contact
                                   ts-probability-payload-bits s14-public-register-key ts-probability-path
                                   svex-eval svex-eval-of-svex-call svex-eval-when-fncall)))))

(defthmd ts-probability-aligned-address-and-lookup-stay-in-range
  (implies (unsigned-byte-p 12 index)
           (and (equal (4vec-concat 2 0 index) (* 4 index))
                (natp (* 4 index)) (unsigned-byte-p 32 (+ 4 (* 4 index)))))
  :hints (("Goal" :in-theory (enable 4vec-concat 2vec-p 2vec->val 2vec logapp ash unsigned-byte-p 4vec-p))))

(defthmd ts-probability-address-form-evals-to-the-aligned-index
  (implies (and (unsigned-byte-p 12 index)
                (equal (svex-eval (ts-probability-address-form bank) env) index))
           (equal (svex-eval (svex-call 'concat (list 2 0 (ts-probability-address-form bank))) env)
                  (* 4 index)))
  :hints (("Goal" :use ts-probability-aligned-address-and-lookup-stay-in-range
           :in-theory (e/d (ts-row-eval-constant-width-concat ts-row-eval-of-integer)
                            (ts-probability-address-form svex-eval svex-eval-of-svex-call
                             svex-eval-when-fncall 4vec-concat)))))

(defthmd ts-probability-memory-bit-slice-is-the-immutable-nibble
  (implies (and (unsigned-byte-p 12 index) (integerp vector))
           (equal (4vec-zero-ext 4
                                 (4vec-part-select (* 4 index) 4 (4vec-concat 16384 vector (4vec-x))))
                  (loghead 4 (logtail (* 4 index) vector))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::logbitp-of-logapp-split unsigned-byte-p
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail)
                                  (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-probability-image-selects-the-fitted-bank
  (implies (unsigned-byte-p 3 bank)
           (and (equal (nth bank *ts-probability-images*) (ts-probability-image bank))
                (integerp (ts-probability-image bank))))
  :hints (("Goal" :use ts-probability-bank-index-is-in-inventory
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-probability-image)
                                        (:e nth) (:e integerp) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-enabled-bank-expression-reads-or-resets
  (let ((reset (svex-eval (ts-probability-contact bank "RESET" nil) env)))
    (implies (and (unsigned-byte-p 3 bank) (unsigned-byte-p 12 index)
                  (bitp reset)
                  (equal (svex-eval (ts-probability-contact bank "CE" nil) env) 1)
                  (equal (svex-eval (ts-probability-address-form bank) env) index))
             (equal (4vec-part-select 0 4 (svex-eval (ts-probability-bank-expected bank) env))
                    (if (equal reset 1) 0
                      (loghead 4 (logtail (* 4 index) (ts-probability-image bank)))))))
  :hints (("Goal"
           :use (ts-probability-bank-low-is-its-payload-expression
                 ts-probability-address-form-evals-to-the-aligned-index
                 ts-probability-aligned-address-and-lookup-stay-in-range
                 ts-probability-image-selects-the-fitted-bank
                 (:instance ts-probability-memory-bit-slice-is-the-immutable-nibble
                            (vector (ts-probability-image bank)))
                 (:instance ts-probability-payload-uses-the-read-lanes-unless-reset
                            (n 4) (bit 0) (base (svex-call 'concat (list 2 0 (ts-probability-address-form bank))))
                            (ce (ts-probability-contact bank "CE" nil))
                            (reset (ts-probability-contact bank "RESET" nil))
                            (image (svex-quote (4vec-concat 16384 (ts-probability-image bank) (4vec-x))))
                            (old (svex-var (s14-public-register-key (ts-probability-path bank "bp_reg_sync")))))
                 (:instance ts-row-read-lanes-form-selected-slice
                            (n 4) (bit 0) (base (svex-call 'concat (list 2 0 (ts-probability-address-form bank))))
                            (en (ts-probability-contact bank "CE" nil))
                            (raw (svex-quote (4vec-concat 16384 (ts-probability-image bank) (4vec-x))))
                            (q (svex-var (s14-public-register-key (ts-probability-path bank "bp_reg_sync"))))))
           :in-theory (union-theories '(ts-probability-quoted-image-evaluates-to-the-numerical-vector
                                        (:e 4vec-zero-ext) (:e bitp) (:e equal) (:e natp)
                                        (:e binary-+) (:e unary--) (:e binary-*) commutativity-of-+
                                        unicity-of-0 fix-of-number
                                        (:compound-recognizer acl2::natp-compound-recognizer))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-bank-captures-its-fitted-table-nibble-or-zero
  (let* ((env (ts-row-edge-env rst rx prior))
         (reset (svex-eval (ts-probability-contact bank "RESET" nil) env))
         (key (s14-public-register-key (ts-probability-path bank "bp_reg_sync"))))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 3 bank) (unsigned-byte-p 12 index)
                  (bitp reset)
                  (equal (svex-eval (ts-probability-contact bank "CE" nil) env) 1)
                  (equal (svex-eval (ts-probability-address-form bank) env) index))
             (equal (4vec-part-select 0 4 (svex-env-lookup key (mv-nth 0 (ts-machine-rise prior (list rst rx)))))
                    (if (equal reset 1) 0
                      (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*)))))))
  :hints (("Goal" :use (ts-probability-bank-real-edge ts-probability-image-selects-the-fitted-bank
                        (:instance ts-probability-enabled-bank-expression-reads-or-resets
                                   (env (ts-row-edge-env rst rx prior))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

; Bind the actual sampled mass contacts to the packed low bits of all banks.
(defun ts-probability-mass-contacts (n bit)
  (if (zp n) nil
    (cons (ts-row-pre-contact-term (concatenate 'string "sampler_mass[" (str::natstr bit) "]"))
          (ts-probability-mass-contacts (1- n) (1+ bit)))))

(defun ts-probability-buffer-key (bank)
  (s14-public-register-key (ts-probability-path bank "bp_reg_sync")))

(defun ts-probability-packed-output-form (n bank)
  (if (zp n) 0
    (svex-call 'concat (list (if (eql n 1) 3 4) (svex-var (ts-probability-buffer-key bank))
                            (ts-probability-packed-output-form (1- n) (1+ (nfix bank)))))))

(defun ts-probability-observed-mass ()
  (svex-rewrite-top (ts-row-pack-bits (ts-probability-mass-contacts 31 0))))

(defun ts-probability-mass-binding ()
  (svex-rewrite-top (ts-probability-packed-output-form 8 0)))

(defthmd ts-probability-mass-form-binding
  (equal (ts-probability-observed-mass) (ts-probability-mass-binding))
  :hints (("Goal" :in-theory (union-theories '((:e ts-probability-observed-mass)
                                              (:e ts-probability-mass-binding) (:e equal))
                                            (theory 'minimal-theory)))))

(defthmd ts-probability-variable-is-its-environment-binding
  (equal (svex-eval (svex-var key) env) (svex-env-lookup key env))
  :hints (("Goal" :in-theory (enable svex-eval))))

(defun ts-probability-pack-returned-nibbles (n bank env)
  (if (zp n) 0
    (4vec-concat (if (eql n 1) 3 4)
                 (svex-env-lookup (ts-probability-buffer-key bank) env)
                 (ts-probability-pack-returned-nibbles (1- n) (1+ (nfix bank)) env))))

(defthmd ts-probability-pack-register-term-denotes-returned-nibbles
  (equal (svex-eval (ts-probability-packed-output-form n bank) env)
         (ts-probability-pack-returned-nibbles n bank env))
  :hints (("Goal" :induct (ts-probability-packed-output-form n bank)
           :in-theory (e/d (ts-probability-packed-output-form ts-probability-pack-returned-nibbles
                            ts-row-eval-constant-width-concat ts-row-eval-of-integer
                            ts-probability-variable-is-its-environment-binding)
                           (svex-eval-of-svex-call svex-eval-when-fncall
                            svex-env-lookup ts-probability-buffer-key)))))

(defthmd ts-probability-mass-pins-denote-the-eight-returned-nibbles
  (equal (svex-eval (ts-probability-observed-mass) env)
         (ts-probability-pack-returned-nibbles 8 0 env))
  :hints (("Goal" :use (ts-probability-mass-form-binding
                        (:instance ts-probability-pack-register-term-denotes-returned-nibbles (n 8) (bank 0)))
           :in-theory (union-theories '(ts-probability-mass-binding
                                        svex-rewrite-top-correct)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-register-is-not-a-static-key
  (implies (unsigned-byte-p 3 bank)
           (let ((key (ts-probability-buffer-key bank)))
             (and (not (svex-env-boundp key (caddr (ts-machine-tables))))
                  (not (svex-env-boundp key '(("service_rst_n" . 0) ("uart_rx_d" . 0)))))))
  :hints (("Goal" :use ts-probability-bank-index-is-in-inventory
           :in-theory (union-theories '(member-equal (:e member-equal) (:e ts-probability-buffer-key)
                                       (:e ts-machine-tables) (:e svex-env-boundp) (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-register-value-is-from-the-supplied-prior
  (implies (unsigned-byte-p 3 bank)
           (equal (svex-env-lookup (ts-probability-buffer-key bank) (ts-row-edge-env rst rx prior))
                  (svex-env-lookup (ts-probability-buffer-key bank) prior)))
  :hints (("Goal" :use (ts-probability-bank-index-is-in-inventory
                        ts-probability-register-is-not-a-static-key)
           :in-theory (union-theories '(ts-row-edge-env s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append (:e ts-probability-buffer-key)
                                        member-equal (:e member-equal) (:e equal) (:e svar-p) (:e svar-fix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-addressed-banks-are-present
  (implies (and (natp n) (natp bank) (< 0 n) (<= (+ bank n) 8))
           (unsigned-byte-p 3 bank))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-probability-packed-registers-ignore-input-prefix
  (implies (and (natp n) (natp bank) (<= (+ bank n) 8))
           (equal (ts-probability-pack-returned-nibbles n bank (ts-row-edge-env rst rx prior))
                  (ts-probability-pack-returned-nibbles n bank prior)))
  :hints (("Goal" :induct (ts-probability-pack-returned-nibbles n bank prior)
           :in-theory (e/d (ts-probability-pack-returned-nibbles ts-probability-addressed-banks-are-present
                            ts-probability-register-value-is-from-the-supplied-prior)
                            (ts-row-edge-env ts-probability-buffer-key svex-env-lookup 4vec-concat)))
          ("Subgoal *1/2" :use ts-probability-addressed-banks-are-present)))

(defun ts-probability-pack-reference (n bank index reset)
  (if (zp n) 0
    (4vec-concat (if (eql n 1) 3 4)
                 (if (equal reset 1) 0 (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*))))
                 (ts-probability-pack-reference (1- n) (1+ (nfix bank)) index reset))))

(defun ts-probability-all-outputs-match (n)
  (declare (xargs :hints (("Goal" :in-theory (disable ts-probability-pack-reference
                                                     exp-words (:e exp-words) nth)))))
  (if (zp n) t
    (and (equal (ts-probability-pack-reference 8 0 (1- n) 0)
                (nth (1- n) (exp-words)))
         (ts-probability-all-outputs-match (1- n)))))

(assert-event (ts-probability-all-outputs-match 4096))

(defthmd ts-probability-qualified-index-has-its-trained-output
  (implies (and (natp n) (natp index) (< index n) (ts-probability-all-outputs-match n))
           (equal (ts-probability-pack-reference 8 0 index 0) (nth index (exp-words))))
  :hints (("Goal" :induct (ts-probability-all-outputs-match n)
           :in-theory (e/d (ts-probability-all-outputs-match)
                           (ts-probability-pack-reference nth exp-words (:e exp-words))))))

(defthmd ts-probability-pack-zeroes-on-reset
  (equal (ts-probability-pack-reference n bank index 1) 0)
  :hints (("Goal" :induct (ts-probability-pack-reference n bank index 1)
           :in-theory (enable ts-probability-pack-reference))))

(defthmd ts-probability-packed-reference-is-the-table-or-zero
  (implies (and (unsigned-byte-p 12 index) (bitp reset))
           (equal (ts-probability-pack-reference 8 0 index reset)
                  (if (equal reset 1) 0 (nth index (exp-words)))))
  :hints (("Goal" :cases ((equal reset 1))
           :use ((:instance ts-probability-qualified-index-has-its-trained-output (n 4096)))
           :in-theory (e/d (unsigned-byte-p integer-range-p ts-probability-pack-zeroes-on-reset)
                           (ts-probability-pack-reference ts-probability-all-outputs-match exp-words (:e exp-words)))
           :do-not-induct t)))

(defun ts-probability-input-samples (bank env)
  (svexlist-eval (ts-probability-bank-inputs bank) env))

(defthmd ts-probability-input-samples-use-the-shared-port
  (implies (unsigned-byte-p 3 bank)
           (equal (ts-probability-input-samples bank env) (ts-probability-input-samples 0 env)))
  :hints (("Goal" :use ts-probability-rom-banks-have-the-same-inputs
           :in-theory (union-theories '(ts-probability-input-samples) (theory 'minimal-theory)))))

(defthmd ts-probability-bank-captures-from-the-shared-port
  (let* ((env (ts-row-edge-env rst rx prior))
         (key (ts-probability-buffer-key bank)))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 3 bank)
                  (unsigned-byte-p 12 index) (bitp reset)
                  (equal (ts-probability-input-samples 0 env) (list 1 reset index)))
             (equal (4vec-part-select 0 4 (svex-env-lookup key (ts-row-state-after prior (list rst rx))))
                    (if (equal reset 1) 0
                      (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*)))))))
  :hints (("Goal" :use (ts-probability-bank-captures-its-fitted-table-nibble-or-zero
                        (:instance ts-probability-input-samples-use-the-shared-port
                                   (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-probability-input-samples ts-probability-bank-inputs
                                        ts-probability-buffer-key ts-row-state-after
                                        svexlist-eval-of-cons svexlist-eval-nil cons-equal (:e bitp) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-visible-concat-uses-only-the-captured-nibble
  (implies (member-equal width '(3 4))
           (equal (4vec-concat width word high)
                  (4vec-concat width (4vec-part-select 0 4 word) high)))
  :hints (("Goal" :cases ((equal width 3))
           :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                            2vec-p 2vec->val bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-probability-returned-bank-extends-the-new-word
  (let* ((env (ts-row-edge-env rst rx prior))
         (key (ts-probability-buffer-key bank)))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 3 bank)
                  (unsigned-byte-p 12 index) (bitp reset)
                  (member-equal width '(3 4))
                  (equal (ts-probability-input-samples 0 env) (list 1 reset index)))
             (equal (4vec-concat width (svex-env-lookup key (ts-row-state-after prior (list rst rx))) high)
                    (4vec-concat width (if (equal reset 1) 0
                                       (loghead 4 (logtail (* 4 index) (nth bank *ts-probability-images*))))
                                 high))))
  :hints (("Goal" :use (ts-probability-bank-captures-from-the-shared-port
                        (:instance ts-probability-visible-concat-uses-only-the-captured-nibble
                                   (word (svex-env-lookup (ts-probability-buffer-key bank)
                                                          (ts-row-state-after prior (list rst rx))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-probability-captured-state-packs-the-evaluated-banks
  (implies (and (natp n) (natp bank) (<= (+ bank n) 8)
                (bitp rst) (bitp rx) (unsigned-byte-p 12 index) (bitp reset)
                (equal (ts-probability-input-samples 0 (ts-row-edge-env rst rx prior)) (list 1 reset index)))
           (equal (ts-probability-pack-returned-nibbles n bank (ts-row-state-after prior (list rst rx)))
                  (ts-probability-pack-reference n bank index reset)))
  :hints (("Goal" :induct (ts-probability-pack-returned-nibbles n bank (ts-row-state-after prior (list rst rx)))
           :in-theory (e/d (ts-probability-pack-returned-nibbles ts-probability-pack-reference)
                           (ts-probability-buffer-key ts-probability-input-samples ts-row-state-after
                            ts-row-edge-env svex-env-lookup 4vec-concat))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use (ts-probability-addressed-banks-are-present
                               (:instance ts-probability-returned-bank-extends-the-new-word
                                          (width (if (eql n 1) 3 4))
                                          (high (ts-probability-pack-reference (1- n) (1+ (nfix bank)) index reset)))))))

(defthmd ts-fitted-probability-lookup-reaches-the-sampler-mass-bus
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-state-after prior (list rst rx))))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 12 index) (bitp reset)
                  (equal (ts-probability-input-samples 0 env) (list 1 reset index)))
             (equal (svex-eval (ts-probability-observed-mass) (ts-row-edge-env next-rst next-rx after))
                    (if (equal reset 1) 0 (nth index (exp-words))))))
  :hints (("Goal" :use (ts-probability-packed-reference-is-the-table-or-zero
                        (:instance ts-probability-captured-state-packs-the-evaluated-banks (n 8) (bank 0))
                        (:instance ts-probability-mass-pins-denote-the-eight-returned-nibbles
                                   (env (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
                        (:instance ts-probability-packed-registers-ignore-input-prefix
                                   (n 8) (bank 0) (rst next-rst) (rx next-rx)
                                   (prior (ts-row-state-after prior (list rst rx)))))
           :in-theory (union-theories '((:e natp) (:e binary-+) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; The fitted 40-bit subtract and bit slice implement the signed-score index.
(fgl::def-fgl-thm ts-probability-fitted-difference-agrees-with-ordered-signed-scores
  (implies (and (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                (<= (logext 40 score) (logext 40 best)))
           (equal (loghead 40 (- best score))
                  (- (logext 40 best) (logext 40 score))))
  :rule-classes nil)

(defthmd ts-probability-lookup-at-fitted-index-is-the-mass
  (implies (and (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                (<= (logext 40 score) (logext 40 best)))
           (let ((index (logtail 8 (loghead 40 (- best score)))))
             (equal (acl2::ts-mass (logext 40 best) (logext 40 score) table)
                    (if (< index 4096) (nfix (nth index table)) 0))))
  :hints (("Goal" :use (ts-probability-fitted-difference-agrees-with-ordered-signed-scores
                        (:instance bitops::logtail-of-ash (acl2::sh2 8) (acl2::sh1 0)
                                   (acl2::x (loghead 40 (- best score)))))
           :in-theory (union-theories '(acl2::ts-mass bitops::ash-of-n-0 acl2::ifix-when-integerp acl2::nfix-when-natp
                                        (:type-prescription acl2::logext-type) (:type-prescription acl2::loghead-type)
                                        (:compound-recognizer acl2::natp-compound-recognizer)
                                        (:e acl2::ifix) (:e acl2::nfix) (:e binary-+) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
