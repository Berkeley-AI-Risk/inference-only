(in-package "SV")
(include-book "fitted-logit-storage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "fitted-head-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

(defun ts-logit-mac-addressed-age (writep)
  (svex-call '=== (list (ts-head-clock-field :age) (if writep 7 0))))

(defun ts-logit-mac-expected-enable (writep)
  (svex-call '?* (list (ts-logit-mac-addressed-age writep) 1 0)))

(defun ts-logit-mac-address-on-selected-clock (plane writep)
  (svex-call '?* (list (ts-logit-mac-addressed-age writep) (ts-logit-base plane writep) 0)))

(defun ts-logit-mac-expected-base (writep)
  (svex-call '?* (list (ts-logit-mac-addressed-age writep) (ts-head-score-expected-address) 0)))

(ts-head-clock-check (ts-logit-enabled 0 nil) (ts-logit-mac-expected-enable nil)
                     ts-logit-mac-low-read-enable-is-age-zero)
(ts-head-clock-check (ts-logit-enabled 1 nil) (ts-logit-mac-expected-enable nil)
                     ts-logit-mac-high-read-enable-is-age-zero)
(ts-head-clock-check (ts-logit-enabled 0 t) (ts-logit-mac-expected-enable t)
                     ts-logit-mac-low-write-enable-is-age-seven)
(ts-head-clock-check (ts-logit-enabled 1 t) (ts-logit-mac-expected-enable t)
                     ts-logit-mac-high-write-enable-is-age-seven)
(ts-head-clock-check (ts-logit-mac-address-on-selected-clock 0 nil) (ts-logit-mac-expected-base nil)
                     ts-logit-mac-low-read-uses-row-index)
(ts-head-clock-check (ts-logit-mac-address-on-selected-clock 1 nil) (ts-logit-mac-expected-base nil)
                     ts-logit-mac-high-read-uses-row-index)
(ts-head-clock-check (ts-logit-mac-address-on-selected-clock 0 t) (ts-logit-mac-expected-base t)
                     ts-logit-mac-low-write-uses-row-index)
(ts-head-clock-check (ts-logit-mac-address-on-selected-clock 1 t) (ts-logit-mac-expected-base t)
                     ts-logit-mac-high-write-uses-row-index)

(local (defthmd ts-logit-mac-word-address-is-32-times-the-row
  (implies (and (unsigned-byte-p 9 (svex-eval (ts-head-clock-field :row) env))
                (equal (svex-eval (ts-head-clock-field :row) env) row))
           (equal (svex-eval (ts-head-score-expected-address) env) (* 32 row)))
  :hints (("Goal"
           :use ((:instance ts-sampler-row-base-numerical-value
                            (row (svex-eval (ts-head-clock-field :row) env)))
                 (:instance ts-row-eval-constant-width-concat
                            (width 5) (low 0) (high (ts-head-clock-field :row))))
           :in-theory (union-theories '(ts-head-score-expected-address (:e ts-head-clock-field)
                                        (:e ts-head-score-index-form)
                                        ts-row-eval-of-integer (:e integerp) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-mac-evaluate-selected-clock
  (let ((selected (equal (svex-eval (ts-head-clock-field :age) env) (if writep 7 0))))
    (and (equal (svex-eval (ts-logit-mac-expected-enable writep) env) (if selected 1 0))
         (equal (svex-eval (ts-logit-mac-expected-base writep) env)
                (if selected (svex-eval (ts-head-score-expected-address) env) 0))
         (equal (svex-eval (ts-logit-mac-address-on-selected-clock plane writep) env)
                (if selected (svex-eval (ts-logit-base plane writep) env) 0))))
  :hints (("Goal" :cases (writep)
           :in-theory (union-theories '(ts-logit-mac-expected-enable ts-logit-mac-expected-base
                                        ts-logit-mac-address-on-selected-clock ts-logit-mac-addressed-age
                                        ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                        ts-row-eval-of-integer member-equal (:e member-equal) (:e integerp)
                                        (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd ts-logit-live-mac-uses-its-indexed-physical-memory-ports
  (let* ((row (svex-eval (ts-head-clock-field :row) env))
         (selected (equal (svex-eval (ts-head-clock-field :age) env) (if writep 7 0))))
    (implies (and (ts-head-clock-live-mac-p env) (member-equal plane '(0 1)) (booleanp writep))
             (and (equal (svex-eval (ts-logit-enabled plane writep) env) (if selected 1 0))
                  (implies selected (equal (svex-eval (ts-logit-base plane writep) env) (* 32 row))))))
  :hints (("Goal" :cases ((equal plane 0) writep)
           :use (ts-logit-mac-low-read-enable-is-age-zero ts-logit-mac-high-read-enable-is-age-zero
                 ts-logit-mac-low-write-enable-is-age-seven ts-logit-mac-high-write-enable-is-age-seven
                 ts-logit-mac-low-read-uses-row-index ts-logit-mac-high-read-uses-row-index
                 ts-logit-mac-low-write-uses-row-index ts-logit-mac-high-write-uses-row-index
                 (:instance ts-logit-mac-word-address-is-32-times-the-row
                            (row (svex-eval (ts-head-clock-field :row) env))))
           :in-theory (union-theories '(ts-head-clock-live-mac-p ts-logit-mac-evaluate-selected-clock
                                        booleanp (:e equal)
                                        member-equal (:e member-equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-logit-joined-output-selects-the-corresponding-bank-lane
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
          (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-logit-fitted-mac-read-lane-comes-from-its-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (env (ts-row-edge-env rst rx before))
         (plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit))
         (row (svex-eval (ts-head-clock-field :row) env))
         (after (ts-row-state-after before (list rst rx))))
    (implies (and (bitp rst) (bitp rx) (natp bit) (< bit 40)
                  (ts-head-clock-live-mac-p env)
                  (equal (svex-eval (ts-head-clock-field :age) env) 0)
                  (ts-logit-ready-write-edges-p plane prefix prior))
             (equal (4vec-part-select bit 1 (svex-eval (ts-logit-physical-output)
                                                       (ts-row-edge-env next-rst next-rx after)))
                    (ts-logit-last-written-lane plane row off prefix prior
                                                (ts-logit-memory-lane plane row off prior)))))
  :hints (("Goal" :use ((:instance ts-logit-live-mac-uses-its-indexed-physical-memory-ports
                                   (env (ts-row-edge-env rst rx (ts-row-replay prefix prior)))
                                   (plane (ts-sampler-row-bit-plane bit)) (writep nil))
                         (:instance ts-logit-captured-lane-is-its-last-physical-write
                                    (plane (ts-sampler-row-bit-plane bit))
                                    (off (ts-sampler-row-bit-offset bit))
                                    (row (svex-eval (ts-head-clock-field :row)
                                                    (ts-row-edge-env rst rx (ts-row-replay prefix prior)))))
                         (:instance ts-sampler-visible-row-bit-is-in-the-selected-bank)
                         (:instance ts-logit-physical-output-is-the-joined-state-word
                                    (rst next-rst) (rx next-rx)
                                    (prior (ts-row-state-after (ts-row-replay prefix prior) (list rst rx))))
                         (:instance ts-logit-joined-output-selects-the-corresponding-bank-lane
                                    (low (svex-env-lookup
                                           (s14-public-register-key (ts-head-score-logit-port 0 "bp_reg_sync"))
                                           (ts-row-state-after (ts-row-replay prefix prior) (list rst rx))))
                                    (high (svex-env-lookup
                                            (s14-public-register-key (ts-head-score-logit-port 1 "bp_reg_sync"))
                                            (ts-row-state-after (ts-row-replay prefix prior) (list rst rx))))))
           :cases ((< bit 32))
           :in-theory (union-theories '(ts-head-clock-live-mac-p
                                        ts-sampler-row-bit-plane
                                        (:e booleanp) (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-logit-mac-next-read-word ()
  (svex-call 'concat
             (list 32 (ts-row-fitted-state-form (ts-head-score-logit-port 0 "bp_reg_sync"))
                   (s14-public-limit-term 8
                      (ts-row-fitted-state-form (ts-head-score-logit-port 1 "bp_reg_sync"))))))

(defun ts-logit-mac-off-read-clock (form)
  (svex-call '?* (list (ts-logit-mac-addressed-age nil) 0 form)))

(defun ts-logit-mac-observed-hold-form ()
  (ts-logit-mac-off-read-clock (ts-logit-mac-next-read-word)))

(defun ts-logit-mac-expected-hold-form ()
  (ts-logit-mac-off-read-clock (ts-logit-joined-output)))

(ts-head-clock-check (ts-logit-mac-observed-hold-form) (ts-logit-mac-expected-hold-form)
                     ts-logit-mac-physical-read-registers-hold-off-the-read-clock)

(local (defthmd ts-logit-mac-off-read-clock-keeps-the-selected-form
  (implies (not (equal (svex-eval (ts-head-clock-field :age) env) 0))
           (equal (svex-eval (ts-logit-mac-off-read-clock form) env) (svex-eval form env)))
  :hints (("Goal" :in-theory (union-theories '(ts-logit-mac-off-read-clock ts-logit-mac-addressed-age
                                               ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                               member-equal (:e member-equal) (:e equal) (:e integerp)
                                               (:e consp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-mac-next-read-form-denotes-the-next-state-word
  (implies (and (bitp rst) (bitp rx))
           (equal (svex-eval (ts-logit-mac-next-read-word) (ts-row-edge-env rst rx prior))
                  (svex-eval (ts-logit-physical-output)
                             (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx))))))
  :hints (("Goal"
           :use ((:instance ts-row-state-form-denotes-actual-observed-clock
                            (name (ts-head-score-logit-port 0 "bp_reg_sync")))
                 (:instance ts-row-state-form-denotes-actual-observed-clock
                            (name (ts-head-score-logit-port 1 "bp_reg_sync")))
                 (:instance ts-logit-physical-output-is-the-joined-state-word
                            (rst next-rst) (rx next-rx) (prior (ts-row-state-after prior (list rst rx)))))
           :in-theory (union-theories '(ts-logit-mac-next-read-word ts-row-state-after
                                        s14-public-limit-term ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer (:e integerp) (:e natp)
                                        mv-nth (:e mv-nth) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t))))

(defthmd ts-logit-live-mac-output-holds-between-physical-reads
  (let* ((env (ts-row-edge-env rst rx prior))
         (next (ts-row-edge-env next-rst next-rx (ts-row-state-after prior (list rst rx)))))
    (implies (and (bitp rst) (bitp rx) (ts-head-clock-live-mac-p env)
                  (not (equal (svex-eval (ts-head-clock-field :age) env) 0)))
             (equal (svex-eval (ts-logit-physical-output) next)
                    (svex-eval (ts-logit-physical-output) env))))
  :hints (("Goal"
           :use (ts-logit-mac-next-read-form-denotes-the-next-state-word
                 (:instance ts-logit-mac-physical-read-registers-hold-off-the-read-clock
                            (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-logit-mac-off-read-clock-keeps-the-selected-form
                            (form (ts-logit-mac-next-read-word)) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-logit-mac-off-read-clock-keeps-the-selected-form
                            (form (ts-logit-joined-output)) (env (ts-row-edge-env rst rx prior)))
                 (:instance ts-logit-physical-output-equals-the-two-read-registers
                            (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-logit-mac-observed-hold-form ts-logit-mac-expected-hold-form)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-logit-mac-issue-lane-keeps-the-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
         (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
         (plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit))
         (row (svex-eval (ts-head-clock-field :row) read-env)))
    (implies (and (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx) (natp bit) (< bit 40)
                  (ts-head-clock-live-mac-p read-env)
                  (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                  (ts-head-clock-live-mac-p hold-env)
                  (ts-logit-ready-write-edges-p plane prefix prior))
             (equal (4vec-part-select bit 1 (svex-eval (ts-logit-physical-output) issue-env))
                    (ts-logit-last-written-lane plane row off prefix prior
                                                (ts-logit-memory-lane plane row off prior)))))
  :hints (("Goal"
           :use ((:instance ts-logit-fitted-mac-read-lane-comes-from-its-last-physical-write
                            (next-rst hold-rst) (next-rx hold-rx))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-replay prefix prior))
                            (next-rst hold-rst) (next-rx hold-rx) (field :age))
                 (:instance ts-logit-live-mac-output-holds-between-physical-reads
                            (prior (ts-row-state-after (ts-row-replay prefix prior) (list rst rx)))
                            (rst hold-rst) (rx hold-rx) (next-rst issue-rst) (next-rx issue-rx)))
           :in-theory (union-theories '(ts-head-clock-model-next
                                        (:e member-equal) (:e loghead) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun ts-logit-mac-issue-clock (form)
  (let ((guard (svex-call 'bitand
                         (list (svex-call '=== (list (ts-head-clock-field :age) 2))
                               (ts-head-clock-sized 40 (ts-logit-physical-output))))))
    (svex-call '?* (list guard form 0))))

(defun ts-logit-mac-observed-accumulator-form ()
  (ts-logit-mac-issue-clock
   (s14-public-limit-term 64 (ts-row-fitted-state-form '("core" . "accumulator")))))

(defun ts-logit-mac-expected-accumulator-form ()
  (ts-logit-mac-issue-clock
   (s14-public-limit-term 64 (svex-call 'signx (list 40 (ts-logit-physical-output))))))

(ts-head-clock-check (ts-logit-mac-observed-accumulator-form) (ts-logit-mac-expected-accumulator-form)
                     ts-logit-mac-next-accumulator-equation-at-issue)

(local (defthmd ts-logit-mac-issue-clock-selects-the-form
  (implies (and (equal (svex-eval (ts-head-clock-field :age) env) 2)
                (unsigned-byte-p 40 (svex-eval (ts-logit-physical-output) env)))
           (equal (svex-eval (ts-logit-mac-issue-clock form) env) (svex-eval form env)))
  :hints (("Goal" :use ((:instance ts-sampler-numerical-word-satisfies-its-svex-width-guard
                                   (width 40) (form (ts-logit-physical-output))))
           :in-theory (union-theories '(ts-logit-mac-issue-clock ts-head-clock-sized
                                               ts-head-clock-eval-constant-test ts-head-clock-eval-boolean-mux
                                               ts-head-clock-eval-boolean-and
                                               member-equal (:e member-equal) (:e equal) (:e integerp) (:e natp)
                                               (:e consp) (:e car) (:e cdr))
                                             (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-mac-sign-extension-at-the-physical-width
  (equal (svex-eval (svex-call 'signx (list 40 form)) env)
         (4vec-sign-ext 40 (svex-eval form env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-sign-ext))))))

(defthmd ts-logit-mac-issue-loads-the-physical-accumulator
  (let* ((env (ts-row-edge-env rst rx prior))
         (after (ts-row-state-after prior (list rst rx)))
         (acc (s14-public-register-key '("core" . "accumulator"))))
    (implies (and (bitp rst) (bitp rx)
                  (ts-head-clock-live-mac-p env)
                  (unsigned-byte-p 40 (svex-eval (ts-logit-physical-output) env))
                  (equal (svex-eval (ts-head-clock-field :age) env) 2))
             (equal (4vec-concat 64 (svex-env-lookup acc after) 0)
                    (4vec-concat 64 (4vec-sign-ext 40 (svex-eval (ts-logit-physical-output) env)) 0))))
  :hints (("Goal" :use ((:instance ts-logit-mac-next-accumulator-equation-at-issue
                                   (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-row-state-form-denotes-actual-observed-clock
                                    (name '("core" . "accumulator")))
                         (:instance ts-logit-mac-issue-clock-selects-the-form
                                    (form (s14-public-limit-term 64 (ts-row-fitted-state-form '("core" . "accumulator"))))
                                    (env (ts-row-edge-env rst rx prior)))
                         (:instance ts-logit-mac-issue-clock-selects-the-form
                                    (form (s14-public-limit-term 64
                                            (svex-call 'signx (list 40 (ts-logit-physical-output)))))
                                    (env (ts-row-edge-env rst rx prior))))
           :in-theory (union-theories '(ts-logit-mac-observed-accumulator-form
                                        ts-logit-mac-expected-accumulator-form
                                        ts-logit-mac-sign-extension-at-the-physical-width ts-row-state-after
                                        s14-public-limit-term ts-row-eval-constant-width-concat
                                        ts-row-eval-of-integer (:e integerp) (:e natp)
                                        mv-nth (:e mv-nth) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-logit-mac-extended-word-keeps-its-forty-data-lanes
  (implies (and (natp bit) (< bit 40))
           (equal (4vec-part-select bit 1 (4vec-concat 64 (4vec-sign-ext 40 word) 0))
                  (4vec-part-select bit 1 word)))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-sign-ext 4vec-zero-ext 4vec-concat
                                   4vec-rsh 4vec-shift-core 2vec-p 2vec->val bitops::logbitp-of-logext
                                   bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                                   bitops::logbitp-of-logapp-split)
                                  (ash expt floor mod logbitp loghead logtail logapp logext)))
          (acl2::logbitp-reasoning :prune-examples nil))))

(defthmd ts-logit-mac-accumulator-lane-comes-from-its-last-physical-write
  (let* ((before (ts-row-replay prefix prior))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
         (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
         (after-issue (ts-row-state-after after-hold (list issue-rst issue-rx)))
         (acc (s14-public-register-key '("core" . "accumulator")))
         (plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit))
         (row (svex-eval (ts-head-clock-field :row) read-env)))
    (implies (and (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx) (bitp issue-rst) (bitp issue-rx)
                  (natp bit) (< bit 40)
                  (ts-head-clock-live-mac-p read-env)
                  (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                  (ts-head-clock-live-mac-p hold-env)
                  (ts-head-clock-live-mac-p issue-env)
                  (unsigned-byte-p 40 (svex-eval (ts-logit-physical-output) issue-env))
                  (ts-logit-ready-write-edges-p plane prefix prior))
             (equal (4vec-part-select bit 1 (4vec-concat 64 (svex-env-lookup acc after-issue) 0))
                    (ts-logit-last-written-lane plane row off prefix prior
                                                (ts-logit-memory-lane plane row off prior)))))
  :hints (("Goal"
           :use (ts-logit-mac-issue-lane-keeps-the-last-physical-write
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-replay prefix prior))
                            (next-rst hold-rst) (next-rx hold-rx) (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-state-after (ts-row-replay prefix prior) (list rst rx)))
                            (rst hold-rst) (rx hold-rx) (next-rst issue-rst) (next-rx issue-rx) (field :age))
                 (:instance ts-logit-mac-issue-loads-the-physical-accumulator
                            (prior (ts-row-state-after
                                    (ts-row-state-after (ts-row-replay prefix prior) (list rst rx))
                                    (list hold-rst hold-rx)))
                            (rst issue-rst) (rx issue-rx)))
           :in-theory (union-theories '(ts-head-clock-model-next ts-logit-mac-extended-word-keeps-its-forty-data-lanes
                                        (:e member-equal) (:e loghead) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
