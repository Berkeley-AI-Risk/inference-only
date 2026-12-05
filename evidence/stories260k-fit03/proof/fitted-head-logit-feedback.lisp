(in-package "SV")
(include-book "fitted-head-activation-retention"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(include-book "centaur/bitops/logbitp-mismatch" :dir :system)
(local (include-book "centaur/bitops/integer-length" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

; A disagreement between a physical 40-bit word and an integer has a lane witness.

(defun ts-head-logit-mismatch-index (word expected)
  (let ((upper (4vec->upper word))
        (lower (4vec->lower word)))
    (bitops::logbitp-mismatch (if (equal upper expected) lower upper) expected)))

(defthmd ts-head-logit-different-in-range-words-have-a-different-bit
  (let ((bit (bitops::logbitp-mismatch left right)))
    (implies (and (unsigned-byte-p 40 left) (unsigned-byte-p 40 right)
                  (not (equal left right)))
             (and (natp bit) (< bit 40)
                  (not (equal (logbitp bit left) (logbitp bit right))))))
  :hints (("Goal"
           :use ((:instance bitops::logbitp-mismatch-upper-bound-for-nonnegatives (a left) (b right))
                 (:instance bitops::logbitp-mismatch-correct (a left) (b right))
                 (:instance bitops::integer-length-when-less-than-exp (x left) (y 40))
                 (:instance bitops::integer-length-when-less-than-exp (x right) (y 40)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (bitops::logbitp-mismatch bitops::logbitp-mismatch-correct
                            bitops::logbitp-mismatch-upper-bound-for-nonnegatives
                            bitops::integer-length-when-less-than-exp))
           :do-not-induct t)))

(defthmd ts-head-logit-one-bit-select-samples-both-rails
  (implies (natp bit)
           (and (equal (4vec->upper (4vec-part-select bit 1 word))
                       (acl2::bool->bit (logbitp bit (4vec->upper word))))
                (equal (4vec->lower (4vec-part-select bit 1 word))
                       (acl2::bool->bit (logbitp bit (4vec->lower word))))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::loghead-1-of-logtail)
                                  (loghead logtail logbitp (tau-system)))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t)))

(defthmd ts-head-logit-integer-has-equal-rails
  (implies (integerp value)
           (and (equal (4vec->upper value) value)
                (equal (4vec->lower value) value)))
  :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower))))

(defthmd ts-head-logit-logbitp-boolean
  (booleanp (logbitp bit word))
  :rule-classes :type-prescription
  :hints (("Goal" :in-theory (enable logbitp))))

(defthm ts-head-logit-disagreeing-rails-imply-unequal
  (implies (or (not (equal (4vec->upper lhs) (4vec->upper rhs)))
               (not (equal (4vec->lower lhs) (4vec->lower rhs))))
           (not (equal lhs rhs)))
  :rule-classes nil
  :hints (("Goal" :in-theory (theory 'minimal-theory))))

(defthm ts-head-logit-matching-rails-imply-integer-equality
  (implies (and (4vec-p word) (integerp expected)
                (equal (4vec->upper word) expected)
                (equal (4vec->lower word) expected))
           (equal word expected))
  :rule-classes nil
  :hints (("Goal" :use ((:instance 4vec-elim (x word)))
           :in-theory (enable 4vec))))

(defthmd ts-head-logit-mismatched-word-is-witnessed-by-an-in-range-lane
  (let ((bit (ts-head-logit-mismatch-index word expected)))
    (implies (and (4vec-p word) (unsigned-byte-p 40 (4vec->upper word))
                  (unsigned-byte-p 40 (4vec->lower word)) (unsigned-byte-p 40 expected)
                  (not (equal word expected)))
             (and (natp bit) (< bit 40)
                  (not (equal (4vec-part-select bit 1 word)
                              (4vec-part-select bit 1 expected))))))
  :hints (("Goal" :cases ((equal (4vec->upper word) expected))
           :use ((:instance ts-head-logit-different-in-range-words-have-a-different-bit
                            (left (4vec->upper word)) (right expected))
                 (:instance ts-head-logit-different-in-range-words-have-a-different-bit
                            (left (4vec->lower word)) (right expected))
                 (:instance ts-head-logit-one-bit-select-samples-both-rails
                            (bit (ts-head-logit-mismatch-index word expected)))
                 (:instance ts-head-logit-one-bit-select-samples-both-rails
                            (bit (ts-head-logit-mismatch-index word expected)) (word expected))
                 ts-head-logit-matching-rails-imply-integer-equality
                 (:instance ts-head-logit-disagreeing-rails-imply-unequal
                            (lhs (4vec-part-select (ts-head-logit-mismatch-index word expected) 1 word))
                            (rhs (4vec-part-select (ts-head-logit-mismatch-index word expected) 1 expected))))
           :in-theory (union-theories '(ts-head-logit-mismatch-index
                                        (:e 4vec->upper) (:e 4vec->lower) (:e acl2::bool->bit)
                                        acl2::bool->bit (:e unsigned-byte-p) (:e equal) (:e ifix) (:e 4vec)
                                        ts-head-logit-integer-has-equal-rails unsigned-byte-p integer-range-p
                                        (:e expt) (:type-prescription ts-head-logit-logbitp-boolean))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors) :do-not-induct t)))

; Bind both write payloads to the same RAM contacts used by the read history.

(defthmd ts-logit-clear-data-packs-the-same-physical-contacts
  (implies (member-equal plane '(0 1))
           (equal (svex-rewrite-top (ts-row-pack-bits (ts-logit-input-bits plane)))
                  (ts-head-entry-logit-data plane)))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-input-bits) (:e ts-row-pack-bits)
                                        (:e svex-rewrite-top) (:e ts-head-entry-logit-data))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-logit-input-width-is-32
  (implies (member-equal plane '(0 1)) (equal (len (ts-logit-input-bits plane)) 32))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-input-bits) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-logit-lane-offset-fits-its-bank
  (implies (unsigned-byte-p 5 off) (and (natp off) (< off 32)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p))))

(defthmd ts-logit-clear-data-lane-agrees-with-the-ram-history
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 5 off))
           (equal (4vec-concat 1 (svex-eval (nth off (ts-logit-input-bits plane)) env) 0)
                  (4vec-part-select off 1 (svex-eval (ts-head-entry-logit-data plane) env))))
  :hints (("Goal"
           :use (ts-logit-input-width-is-32 ts-logit-clear-data-packs-the-same-physical-contacts
                 (:instance svex-rewrite-top-correct (x (ts-row-pack-bits (ts-logit-input-bits plane))))
                 (:instance ts-sampler-packed-svex-bit-is-the-addressed-term
                            (bits (ts-logit-input-bits plane)))
                 ts-logit-lane-offset-fits-its-bank)
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-logit-single-mac-store-supplies-its-own-row
  (let* ((env (ts-row-edge-env rst rx prior))
         (row (svex-eval (ts-head-clock-field :row) env)))
    (implies (and (bitp rst) (bitp rx) (member-equal plane '(0 1)) (unsigned-byte-p 5 off)
                  (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 7))
             (and (ts-logit-ready-write-edges-p plane (list (list rst rx)) prior)
                  (equal (ts-logit-last-written-lane plane row off (list (list rst rx)) prior held)
                         (4vec-part-select off 1 (svex-eval (ts-head-entry-logit-data plane) env))))))
  :hints (("Goal" :use ((:instance ts-logit-live-mac-uses-its-indexed-physical-memory-ports
                                   (env (ts-row-edge-env rst rx prior)) (writep t))
                         (:instance ts-sampler-aligned-base-address-selects-the-row
                                    (row (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx prior))))
                         (:instance ts-logit-clear-data-lane-agrees-with-the-ram-history
                                    (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-logit-ready-write-edges-p ts-logit-last-written-lane
                                        ts-head-clock-live-mac-p
                                        (:e booleanp) (:e bitp) (:e equal) (:e endp) (:e member-equal)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-logit-replay-single-binary-sample
  (equal (ts-row-replay (list (list rst rx)) prior) (ts-row-state-after prior (list rst rx)))
  :hints (("Goal" :in-theory (union-theories '(ts-row-replay car-cons cdr-cons (:e endp))
                                             (theory 'minimal-theory)))))

(defthmd ts-logit-bus-components-fit-forty-bits
  (let ((word (svex-eval (ts-logit-physical-output) (ts-row-edge-env rst rx prior))))
    (and (4vec-p word)
         (unsigned-byte-p 40 (4vec->upper word))
         (unsigned-byte-p 40 (4vec->lower word))))
  :hints (("Goal" :use ts-logit-physical-output-is-the-joined-state-word
           :in-theory (e/d (4vec-concat bitops::unsigned-byte-p-of-logapp)
                            (svex-eval unsigned-byte-p logapp (tau-system)))
           :do-not-induct t)))

(defthmd ts-logit-joined-output-selects-the-corresponding-bank-lane
  (implies (and (natp bit) (< bit 40))
           (equal (4vec-part-select bit 1 (4vec-concat 32 low (4vec-concat 8 high 0)))
                  (4vec-part-select (ts-sampler-row-bit-offset bit) 1
                                    (if (equal (ts-sampler-row-bit-plane bit) 0) low high))))
  :hints (("Goal" :cases ((< bit 32))
           :in-theory (e/d (ts-sampler-row-bit-offset ts-sampler-row-bit-plane
                            4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                            2vec-p 2vec->val bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                            bitops::logbitp-of-logapp-split)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

; Compare the full next issue word with the preceding store through the two banks.

(defun ts-head-logit-store-word (env)
  (4vec-concat 32 (svex-eval (ts-head-entry-logit-data 0) env)
    (4vec-concat 8 (svex-eval (ts-head-entry-logit-data 1) env) 0)))

(defthmd ts-head-logit-next-issue-preserves-the-preceding-store-lane
  (let* ((store (ts-row-edge-env store-rst store-rx prior))
         (post-store (ts-row-state-after prior (list store-rst store-rx)))
         (read (ts-row-edge-env rst rx post-store))
         (post-read (ts-row-state-after post-store (list rst rx)))
         (hold (ts-row-edge-env hold-rst hold-rx post-read))
         (post-hold (ts-row-state-after post-read (list hold-rst hold-rx)))
         (issue (ts-row-edge-env issue-rst issue-rx post-hold)))
    (implies (and (bitp store-rst) (bitp store-rx) (bitp rst) (bitp rx)
                  (bitp hold-rst) (bitp hold-rx)
                  (natp bit) (< bit 40)
                  (ts-head-clock-live-mac-p store)
                  (equal (svex-eval (ts-head-clock-field :age) store) 7)
                  (< (svex-eval (ts-head-clock-field :column) store) 63)
                  (ts-head-clock-live-mac-p read)
                  (ts-head-clock-live-mac-p hold))
             (equal (4vec-part-select bit 1 (svex-eval (ts-logit-physical-output) issue))
                    (4vec-part-select bit 1 (ts-head-logit-store-word store)))))
  :hints (("Goal"
           :use ((:instance ts-logit-mac-issue-lane-keeps-the-last-physical-write
                            (prefix (list (list store-rst store-rx))))
                 (:instance ts-logit-single-mac-store-supplies-its-own-row
                            (rst store-rst) (rx store-rx)
                            (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))
                            (held (ts-logit-memory-lane (ts-sampler-row-bit-plane bit)
                                     (svex-eval (ts-head-clock-field :row) (ts-row-edge-env rst rx
                                            (ts-row-state-after prior (list store-rst store-rx))))
                                      (ts-sampler-row-bit-offset bit) prior)))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (rst store-rst) (rx store-rx) (next-rst rst) (next-rx rx) (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (rst store-rst) (rx store-rx) (next-rst rst) (next-rx rx) (field :row))
                 (:instance ts-logit-joined-output-selects-the-corresponding-bank-lane
                            (low (svex-eval (ts-head-entry-logit-data 0) (ts-row-edge-env store-rst store-rx prior)))
                            (high (svex-eval (ts-head-entry-logit-data 1) (ts-row-edge-env store-rst store-rx prior))))
                 ts-sampler-visible-row-bit-is-in-the-selected-bank)
           :in-theory (union-theories '(ts-logit-replay-single-binary-sample ts-head-clock-model-next
                                        ts-head-logit-store-word member-equal
                                        (:e loghead) (:e binary-+) (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-next-issue-reads-the-preceding-store-word
  (let* ((store (ts-row-edge-env store-rst store-rx prior))
         (post-store (ts-row-state-after prior (list store-rst store-rx)))
         (read (ts-row-edge-env rst rx post-store))
         (post-read (ts-row-state-after post-store (list rst rx)))
         (hold (ts-row-edge-env hold-rst hold-rx post-read))
         (post-hold (ts-row-state-after post-read (list hold-rst hold-rx)))
         (issue (ts-row-edge-env issue-rst issue-rx post-hold))
         (word (ts-head-logit-store-word store)))
    (implies (and (bitp store-rst) (bitp store-rx) (bitp rst) (bitp rx)
                  (bitp hold-rst) (bitp hold-rx) (unsigned-byte-p 40 word)
                  (ts-head-clock-live-mac-p store)
                  (equal (svex-eval (ts-head-clock-field :age) store) 7)
                  (< (svex-eval (ts-head-clock-field :column) store) 63)
                  (ts-head-clock-live-mac-p read)
                  (ts-head-clock-live-mac-p hold))
             (equal (svex-eval (ts-logit-physical-output) issue) word)))
  :hints (("Goal"
           :use ((:instance ts-logit-bus-components-fit-forty-bits
                            (rst issue-rst) (rx issue-rx)
                            (prior (ts-row-state-after
                                    (ts-row-state-after (ts-row-state-after prior (list store-rst store-rx))
                                                       (list rst rx))
                                    (list hold-rst hold-rx))))
                 (:instance ts-head-logit-mismatched-word-is-witnessed-by-an-in-range-lane
                            (word (svex-eval (ts-logit-physical-output)
                                      (ts-row-edge-env issue-rst issue-rx
                                        (ts-row-state-after
                                         (ts-row-state-after (ts-row-state-after prior (list store-rst store-rx))
                                                            (list rst rx))
                                         (list hold-rst hold-rx)))))
                            (expected (ts-head-logit-store-word (ts-row-edge-env store-rst store-rx prior))))
                 (:instance ts-head-logit-next-issue-preserves-the-preceding-store-lane
                            (bit (ts-head-logit-mismatch-index
                                   (svex-eval (ts-logit-physical-output)
                                     (ts-row-edge-env issue-rst issue-rx
                                       (ts-row-state-after
                                        (ts-row-state-after (ts-row-state-after prior (list store-rst store-rx))
                                                           (list rst rx))
                                        (list hold-rst hold-rx))))
                                   (ts-head-logit-store-word (ts-row-edge-env store-rst store-rx prior))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-forty-bits-ignore-sign-extension-and-framing
  (implies (unsigned-byte-p 40 word)
           (equal (4vec-concat 40 (4vec-concat 64 (4vec-sign-ext 40 word) 0) 0) word))
  :hints (("Goal"
           :in-theory (e/d (4vec-concat 4vec-sign-ext 2vec-p 2vec->val
                            bitops::logbitp-of-loghead-split bitops::logbitp-of-logapp-split
                            bitops::logbitp-of-logext unsigned-byte-p)
                           (ash expt floor mod logbitp loghead logtail logapp logext)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-logit-forty-bits-ignore-sixty-four-bit-framing
  (equal (4vec-concat 40 (4vec-concat 64 word 0) 0)
         (4vec-concat 40 word 0))
  :hints (("Goal"
           :in-theory (e/d (4vec-concat 2vec-p 2vec->val
                            bitops::logbitp-of-loghead-split bitops::logbitp-of-logapp-split)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-logit-eval-register-variable
  (equal (svex-eval (svex-var name) env)
         (svex-env-lookup name env))
  :hints (("Goal" :in-theory (enable svex-eval))))

(defthmd ts-head-logit-accumulator-is-a-state-path
  (ts-head-weight-path-compatible-p '("core" . "accumulator"))
  :hints (("Goal" :in-theory (union-theories '((:e ts-head-weight-path-compatible-p))
                                             (theory 'minimal-theory)))))

(defthmd ts-head-logit-accumulator-contact-comes-from-the-physical-state
  (equal (svex-eval (ts-head-arithmetic-field :acc) (ts-row-edge-env rst rx prior))
         (4vec-concat 40 (svex-env-lookup (s14-public-register-key '("core" . "accumulator")) prior) 0))
  :hints (("Goal" :use ts-head-logit-accumulator-is-a-state-path
           :in-theory (union-theories '(ts-head-arithmetic-field ts-head-arithmetic-width
                                        ts-head-arithmetic-register s14-public-limit-term
                                        ts-row-eval-constant-width-concat ts-row-eval-of-integer
                                        ts-head-logit-eval-register-variable ts-row-edge-env
                                        s14-public-base-env ts-row-lookup-of-binding
                                        svex-env-lookup-of-append svar-fix-when-svar-p
                                        ts-head-weight-path-compatible-p
                                        (:e natp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-accumulator-captures-the-whole-word
  (let* ((issue (ts-row-edge-env rst rx prior))
         (capture (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))
         (word (svex-eval (ts-logit-physical-output) issue)))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p issue)
                  (equal (svex-eval (ts-head-clock-field :age) issue) 2)
                  (unsigned-byte-p 40 word))
             (equal (svex-eval (ts-head-arithmetic-field :acc) capture) word)))
  :hints (("Goal"
           :use (ts-logit-mac-issue-loads-the-physical-accumulator
                 (:instance ts-head-logit-accumulator-contact-comes-from-the-physical-state
                            (rst next-rst) (rx next-rx) (prior (ts-row-state-after prior (list rst rx))))
                 (:instance ts-head-logit-forty-bits-ignore-sixty-four-bit-framing
                            (word (svex-env-lookup (s14-public-register-key '("core" . "accumulator"))
                                    (ts-row-state-after prior (list rst rx)))))
                 (:instance ts-head-logit-forty-bits-ignore-sign-extension-and-framing
                            (word (svex-eval (ts-logit-physical-output) (ts-row-edge-env rst rx prior)))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-head-logit-next-column-captures-the-preceding-store
  (let* ((store (ts-row-edge-env store-rst store-rx prior))
         (post-store (ts-row-state-after prior (list store-rst store-rx)))
         (read (ts-row-edge-env rst rx post-store))
         (post-read (ts-row-state-after post-store (list rst rx)))
         (hold (ts-row-edge-env hold-rst hold-rx post-read))
         (post-hold (ts-row-state-after post-read (list hold-rst hold-rx)))
         (issue (ts-row-edge-env issue-rst issue-rx post-hold))
         (capture (ts-row-edge-env capture-rst capture-rx
                      (ts-row-state-after post-hold (list issue-rst issue-rx))))
         (word (ts-head-logit-store-word store))
         (column (svex-eval (ts-head-clock-field :column) store)))
    (implies (and (bitp store-rst) (bitp store-rx) (bitp rst) (bitp rx)
                  (bitp hold-rst) (bitp hold-rx) (bitp issue-rst) (bitp issue-rx)
                  (unsigned-byte-p 40 word)
                  (ts-head-clock-live-mac-p store)
                  (equal (svex-eval (ts-head-clock-field :age) store) 7)
                  (< column 63)
                  (ts-head-clock-live-mac-p read) (ts-head-clock-live-mac-p hold)
                  (ts-head-clock-live-mac-p issue))
             (and (equal (svex-eval (ts-head-clock-field :age) issue) 2)
                  (equal (svex-eval (ts-head-arithmetic-field :acc) capture) word))))
  :hints (("Goal"
           :use (ts-head-logit-next-issue-reads-the-preceding-store-word
                 (:instance ts-head-logit-accumulator-captures-the-whole-word
                            (prior (ts-row-state-after
                                     (ts-row-state-after (ts-row-state-after prior (list store-rst store-rx))
                                                         (list rst rx))
                                     (list hold-rst hold-rx)))
                            (rst issue-rst) (rx issue-rx)
                            (next-rst capture-rst) (next-rx capture-rx))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (rst store-rst) (rx store-rx) (next-rst rst) (next-rx rx) (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-state-after prior (list store-rst store-rx)))
                            (rst rst) (rx rx) (next-rst hold-rst) (next-rx hold-rx) (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-state-after (ts-row-state-after prior (list store-rst store-rx))
                                                       (list rst rx)))
                            (rst hold-rst) (rx hold-rx) (next-rst issue-rst) (next-rx issue-rx) (field :age)))
           :in-theory (union-theories '(ts-head-clock-model-next
                                        (:e loghead) (:e binary-+) (:e member-equal) (:e equal) (:e <)
                                        (:e integerp) (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Join the two physical write-data slices into the defined 40-bit arithmetic result.

(defthmd ts-head-logit-rejoin-numeric-slices
  (implies (unsigned-byte-p 40 sum)
           (equal (4vec-concat 32 (loghead 32 sum) (4vec-concat 8 (loghead 8 (logtail 32 sum)) 0))
                  sum))
  :hints (("Goal"
           :in-theory (e/d (4vec-concat 2vec-p 2vec->val unsigned-byte-p
                            bitops::logbitp-of-logtail bitops::logbitp-of-logapp-split
                            bitops::logbitp-of-loghead-split)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-head-logit-truncated-word-is-defined
  (unsigned-byte-p 40 (loghead 40 value)))

(defthmd ts-head-logit-complete-slot-stores-a-defined-dot-step
  (let* ((issue (ts-head-arithmetic-slot-env 0 pins prior))
         (capture (ts-head-arithmetic-slot-env 1 pins prior))
         (store (ts-head-arithmetic-slot-env 5 pins prior))
         (w (svex-eval (ts-head-arithmetic-field :weight) issue))
         (a (svex-eval (ts-head-arithmetic-field :norm) issue))
         (acc (svex-eval (ts-head-arithmetic-field :acc) capture))
         (sum (loghead 40 (+ acc (* (logext 10 w) (logext 16 a))))))
    (implies (and (ts-head-arithmetic-live-slot-p pins prior)
                  (unsigned-byte-p 10 w) (unsigned-byte-p 16 a) (unsigned-byte-p 40 acc))
             (and (unsigned-byte-p 40 (ts-head-logit-store-word store))
                  (equal (ts-head-logit-store-word store) sum))))
  :hints (("Goal"
           :use (ts-head-arithmetic-complete-slot-stores-the-signed-dot-step
                 (:instance ts-head-logit-rejoin-numeric-slices
                            (sum (loghead 40 (+ (svex-eval (ts-head-arithmetic-field :acc)
                                                           (ts-head-arithmetic-slot-env 1 pins prior))
                                                (* (logext 10 (svex-eval (ts-head-arithmetic-field :weight)
                                                                        (ts-head-arithmetic-slot-env 0 pins prior)))
                                                   (logext 16 (svex-eval (ts-head-arithmetic-field :norm)
                                                                        (ts-head-arithmetic-slot-env 0 pins prior)))))))))
           :in-theory (union-theories '(ts-head-logit-store-word ts-head-logit-truncated-word-is-defined (:e natp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
