(in-package "SV")
(include-book "fitted-logit-mac"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/logbitp-mismatch" :dir :system))
(local (include-book "centaur/bitops/integer-length" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))

; The clear pass and RAM history name the same physical write contacts.
(local (defthmd ts-logit-clear-enable-uses-the-same-physical-contact
  (implies (member-equal plane '(0 1))
           (equal (svex-rewrite-top (ts-logit-enabled plane t))
                  (ts-head-entry-logit-ce plane)))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-enabled) (:e svex-rewrite-top)
                                        (:e ts-head-entry-logit-ce))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defun ts-logit-clear-record-p (record)
  (let ((row (caddr record)))
    (and (unsigned-byte-p 9 row)
         (equal record (ts-head-entry-expected-logit-write row)))))

(defun ts-logit-clear-trace-p (events)
  (if (endp events) t
    (and (ts-logit-clear-record-p (car events))
         (ts-logit-clear-trace-p (cdr events)))))

(defun ts-logit-cleared-in-trace-p (row events)
  (if (endp events) nil
    (or (equal row (caddar events))
        (ts-logit-cleared-in-trace-p row (cdr events)))))

(local (defthmd ts-logit-zero-word-has-zero-lanes
  (implies (natp off) (equal (4vec-part-select off 1 0) 0))
  :hints (("Goal" :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core)))))

(local (defthmd ts-logit-clear-address-packs-the-same-physical-contacts
  (implies (member-equal plane '(0 1))
           (equal (svex-rewrite-top (ts-row-pack-bits (ts-logit-address-bits plane t)))
                  (ts-head-entry-logit-address plane)))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-address-bits) (:e ts-row-pack-bits)
                                        (:e svex-rewrite-top) (:e ts-head-entry-logit-address))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-clear-data-packs-the-same-physical-contacts
  (implies (member-equal plane '(0 1))
           (equal (svex-rewrite-top (ts-row-pack-bits (ts-logit-input-bits plane)))
                  (ts-head-entry-logit-data plane)))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-input-bits) (:e ts-row-pack-bits)
                                        (:e svex-rewrite-top) (:e ts-head-entry-logit-data))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-clear-enable-agrees-with-the-ram-history
  (implies (member-equal plane '(0 1))
           (equal (svex-eval (ts-logit-enabled plane t) env)
                  (svex-eval (ts-head-entry-logit-ce plane) env)))
  :hints (("Goal" :use (ts-logit-clear-enable-uses-the-same-physical-contact
                        (:instance svex-rewrite-top-correct (x (ts-logit-enabled plane t))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-logit-clear-index-agrees-with-the-ram-history
  (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                (equal (svex-eval (ts-head-entry-logit-address plane) env) row))
           (and (equal (svex-eval (ts-logit-base plane t) env) (* 32 row))
                (equal (logtail 5 (svex-eval (ts-logit-base plane t) env)) row)))
  :hints (("Goal" :use (ts-logit-clear-address-packs-the-same-physical-contacts
                        ts-sampler-row-base-numerical-value ts-sampler-aligned-base-address-selects-the-row
                        (:instance svex-rewrite-top-correct (x (ts-row-pack-bits (ts-logit-address-bits plane t))))
                        (:instance ts-row-eval-constant-width-concat
                                   (width 5) (low 0) (high (ts-row-pack-bits (ts-logit-address-bits plane t)))))
           :in-theory (union-theories '(ts-logit-base ts-row-eval-of-integer (:e natp) (:e integerp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-input-width-is-32
  (implies (member-equal plane '(0 1)) (equal (len (ts-logit-input-bits plane)) 32))
  :hints (("Goal" :cases ((equal plane 0))
           :in-theory (union-theories '(member-equal (:e member-equal) (:e equal) (:e car) (:e cdr)
                                        (:e consp) (:e ts-logit-input-bits) (:e len))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-lane-offset-fits-its-bank
  (implies (unsigned-byte-p 5 off) (and (natp off) (< off 32)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd ts-logit-clear-data-lane-agrees-with-the-ram-history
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
           :do-not-induct t))))

(local (defthmd ts-logit-absent-clear-event-means-both-ports-are-disabled
  (implies (and (member-equal plane '(0 1)) (not (ts-head-entry-logit-write env)))
           (equal (svex-eval (ts-logit-enabled plane t) env) 0))
  :hints (("Goal" :cases ((equal plane 0) (equal plane 1))
           :use (ts-logit-clear-enable-agrees-with-the-ram-history)
           :in-theory (union-theories '(ts-head-entry-logit-write member-equal
                                        (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd ts-logit-compare-record-pairs
  (equal (equal (cons a b) (cons c d))
         (and (equal a c) (equal b d)))))

(local (defthmd ts-logit-clear-record-denotes-an-enabled-zero-write
  (let* ((record (ts-head-entry-logit-write env))
         (row (caddr record)))
    (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 5 off)
                  (ts-logit-clear-record-p record))
             (and (equal (svex-eval (ts-logit-enabled plane t) env) 1)
                  (unsigned-byte-p 9 row)
                  (equal (svex-eval (ts-logit-base plane t) env) (* 32 row))
                  (equal (logtail 5 (svex-eval (ts-logit-base plane t) env)) row)
                  (equal (4vec-concat 1 (svex-eval (nth off (ts-logit-input-bits plane)) env) 0) 0))))
  :hints (("Goal" :cases ((equal plane 0) (equal plane 1))
           :use (ts-logit-clear-enable-agrees-with-the-ram-history
                 (:instance ts-logit-clear-index-agrees-with-the-ram-history
                            (row (caddr (ts-head-entry-logit-write env))))
                 ts-logit-clear-data-lane-agrees-with-the-ram-history
                 ts-logit-lane-offset-fits-its-bank
                 ts-logit-zero-word-has-zero-lanes)
           :in-theory (union-theories '(ts-logit-clear-record-p ts-head-entry-logit-write
                                        ts-head-entry-expected-logit-write member-equal
                                        ts-logit-compare-record-pairs (:e unsigned-byte-p)
                                        (:e member-equal) (:e equal) (:e consp) (:e car) (:e cdr)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-logit-clear-observer-on-a-nonempty-history
  (implies (consp history)
           (let* ((pins (car history))
                  (env (ts-row-edge-env (car pins) (cadr pins) prior))
                  (event (ts-head-entry-logit-write env))
                  (later (ts-head-entry-observed-logit-writes (cdr history) (ts-row-state-after prior pins))))
             (equal (ts-head-entry-observed-logit-writes history prior)
                    (if event (cons event later) later))))
  :hints (("Goal" :expand ((ts-head-entry-observed-logit-writes history prior))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-logit-clear-window-has-binary-first-pins-and-a-live-suffix
  (implies (and (consp history) (ts-head-entry-live-clear-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history))
                (ts-head-entry-live-clear-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))
  :hints (("Goal" :expand ((ts-head-entry-live-clear-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun ts-logit-induct-over-clear-observations (history prior pos row held)
  (if (endp history) (list prior pos row held)
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (event (ts-head-entry-logit-write env))
           (next-held (if (and event (equal (caddr event) row)) 0 held)))
      (ts-logit-induct-over-clear-observations (cdr history)
                                               (ts-row-state-after prior pins) (1+ pos) row next-held)))))

(defthmd ts-logit-clear-journal-determines-the-last-physical-write
  (let ((events (ts-head-entry-observed-logit-writes history prior)))
    (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 5 off)
                  (ts-head-entry-live-clear-window-p history prior pos)
                  (ts-logit-clear-trace-p events))
             (and (ts-logit-ready-write-edges-p plane history prior)
                  (equal (ts-logit-last-written-lane plane row off history prior held)
                         (if (ts-logit-cleared-in-trace-p row events) 0 held)))))
  :hints (("Goal" :induct (ts-logit-induct-over-clear-observations history prior pos row held)
           :in-theory (union-theories '((:induction ts-logit-induct-over-clear-observations))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :use (ts-logit-clear-observer-on-a-nonempty-history
                 ts-logit-clear-window-has-binary-first-pins-and-a-live-suffix
                 (:instance ts-logit-clear-record-denotes-an-enabled-zero-write
                            (env (ts-row-edge-env (caar history) (cadar history) prior)))
                 (:instance ts-logit-absent-clear-event-means-both-ports-are-disabled
                            (env (ts-row-edge-env (caar history) (cadar history) prior))))
           :expand ((ts-logit-ready-write-edges-p plane history prior)
                    (ts-logit-last-written-lane plane row off history prior held))
           :in-theory (union-theories '(ts-logit-clear-trace-p ts-logit-cleared-in-trace-p
                                        car-cons cdr-cons (:e consp) (:e equal) (:e bitp) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((ts-logit-ready-write-edges-p plane history prior)
                    (ts-logit-last-written-lane plane row off history prior held)
                    (ts-head-entry-observed-logit-writes history prior))
           :in-theory (union-theories '(ts-logit-cleared-in-trace-p (:e endp)) (theory 'minimal-theory)))))

(local (defthmd ts-logit-ordered-zero-writes-cover-their-row-interval
  (implies (and (natp left) (natp index) (<= (+ index left) 512) (natp row))
           (let ((events (ts-head-entry-logit-rows-with-zero-payload left index)))
             (and (ts-logit-clear-trace-p events)
                  (equal (ts-logit-cleared-in-trace-p row events)
                         (and (<= index row) (< row (+ index left)))))))
  :hints (("Goal"
           :induct (ts-head-entry-logit-rows-with-zero-payload left index)
           :in-theory (enable ts-logit-clear-trace-p ts-logit-cleared-in-trace-p
                              ts-logit-clear-record-p ts-head-entry-logit-rows-with-zero-payload
                              ts-head-entry-expected-logit-write unsigned-byte-p integer-range-p)))))

(defthmd ts-logit-complete-fitted-clear-initializes-every-physical-row
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (equal (len history) 4096)
                  (ts-head-entry-clear-at-position-p first 0)
                  (ts-head-entry-live-clear-window-p history prior 0)
                  (member-equal plane '(0 1)) (unsigned-byte-p 9 row) (unsigned-byte-p 5 off))
             (and (ts-logit-ready-write-edges-p plane history prior)
                  (equal (ts-logit-memory-lane plane row off (ts-row-replay history prior)) 0))))
  :hints (("Goal"
           :use (ts-head-entry-full-clear-pass-issues-all-512-physical-zero-writes
                 (:instance ts-logit-ordered-zero-writes-cover-their-row-interval
                            (left 512) (index 0))
                 (:instance ts-logit-clear-journal-determines-the-last-physical-write
                            (pos 0) (held (ts-logit-memory-lane plane row off prior)))
                 (:instance ts-logit-memory-lane-is-its-last-physical-write (probe row)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp
                                        (:e natp) (:e integerp) (:e equal) (:e binary-+) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-logit-single-mac-store-supplies-its-own-row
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
           :do-not-induct t))))

(local (defthmd ts-logit-replay-single-binary-sample
  (equal (ts-row-replay (list (list rst rx)) prior) (ts-row-state-after prior (list rst rx)))
  :hints (("Goal" :in-theory (union-theories '(ts-row-replay car-cons cdr-cons (:e endp))
                                             (theory 'minimal-theory))))))

(defthmd ts-logit-next-column-accumulator-uses-the-preceding-mac-write
  (let* ((store-env (ts-row-edge-env store-rst store-rx prior))
         (after-store (ts-row-state-after prior (list store-rst store-rx)))
         (read-env (ts-row-edge-env rst rx after-store))
         (after-read (ts-row-state-after after-store (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
         (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
         (after-issue (ts-row-state-after after-hold (list issue-rst issue-rx)))
         (acc (s14-public-register-key '("core" . "accumulator")))
         (plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit)))
    (implies (and (bitp store-rst) (bitp store-rx) (bitp rst) (bitp rx)
                  (bitp hold-rst) (bitp hold-rx) (bitp issue-rst) (bitp issue-rx)
                  (natp bit) (< bit 40)
                  (ts-head-clock-live-mac-p store-env)
                  (equal (svex-eval (ts-head-clock-field :age) store-env) 7)
                  (< (svex-eval (ts-head-clock-field :column) store-env) 63)
                  (ts-head-clock-live-mac-p read-env)
                  (ts-head-clock-live-mac-p hold-env)
                  (ts-head-clock-live-mac-p issue-env)
                  (unsigned-byte-p 40 (svex-eval (ts-logit-physical-output) issue-env)))
             (equal (4vec-part-select bit 1 (4vec-concat 64 (svex-env-lookup acc after-issue) 0))
                    (4vec-part-select off 1 (svex-eval (ts-head-entry-logit-data plane) store-env)))))
  :hints (("Goal"
           :use ((:instance ts-logit-mac-accumulator-lane-comes-from-its-last-physical-write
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
                 ts-sampler-visible-row-bit-is-in-the-selected-bank)
           :in-theory (union-theories '(ts-logit-replay-single-binary-sample ts-head-clock-model-next
                                        (:e loghead) (:e binary-+) (:e member-equal) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-logit-mac-before-a-row-cannot-be-writing-it
  (implies (and (ts-head-clock-live-mac-p env)
                (< (ts-head-clock-position env) (* 512 row)))
           (not (equal (svex-eval (ts-head-clock-field :row) env) row)))
  :hints (("Goal" :in-theory (e/d (ts-head-clock-live-mac-p ts-head-clock-position
                                   ts-head-clock-pack-position unsigned-byte-p integer-range-p)
                                  (ts-head-clock-field ts-head-clock-control-word svex-eval (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-logit-mac-before-a-row-has-a-legal-nonmatching-write
  (let* ((enable (svex-eval (ts-logit-enabled plane t) env))
         (base (svex-eval (ts-logit-base plane t) env)))
    (implies (and (member-equal plane '(0 1)) (ts-head-clock-live-mac-p env)
                  (< (ts-head-clock-position env) (* 512 row)))
             (and (or (equal enable 0) (equal enable 1))
                  (implies (equal enable 1)
                           (and (unsigned-byte-p 9 (logtail 5 base))
                                (equal base (* 32 (logtail 5 base)))
                                (not (equal (logtail 5 base) row)))))))
  :hints (("Goal" :use ((:instance ts-logit-live-mac-uses-its-indexed-physical-memory-ports (writep t))
                         (:instance ts-sampler-aligned-base-address-selects-the-row
                                    (row (svex-eval (ts-head-clock-field :row) env)))
                         ts-logit-mac-before-a-row-cannot-be-writing-it)
           :in-theory (union-theories '(ts-head-clock-live-mac-p (:e booleanp) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd ts-logit-live-mac-window-head-and-tail
  (implies (and (consp history) (ts-head-clock-uncanceled-window-p history prior pos))
           (and (bitp (caar history)) (bitp (cadar history))
                (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history)) (1+ pos))))
  :hints (("Goal" :expand ((ts-head-clock-uncanceled-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-logit-live-mac-window-supplies-next-edge
  (implies (and (consp history) (consp (cdr history)) (natp pos)
                (ts-head-clock-uncanceled-window-p history prior pos))
           (and (< pos 262143)
                (equal (svex-eval (ts-control-cancel-form)
                                  (ts-row-edge-env (caadr history) (cadadr history)
                                                   (ts-row-state-after prior (car history))))
                       0)))
  :hints (("Goal" :expand ((ts-head-clock-uncanceled-window-p history prior pos)
                           (ts-head-clock-uncanceled-window-p (cdr history) (ts-row-state-after prior (car history))
                                                              (1+ pos)))
           :in-theory (e/d ()
                           (ts-head-clock-uncanceled-window-p ts-row-edge-env ts-row-state-after
                            ts-control-cancel-form svex-eval (tau-system)))
           :do-not '(preprocess generalize eliminate-destructors)
           :do-not-induct t))))

(local (defthmd ts-logit-nonempty-prefix-starts-before-its-end
  (implies (and (consp history) (natp pos) (integerp limit) (<= (+ pos (len history)) limit))
           (and (< pos limit) (<= (+ (1+ pos) (len (cdr history))) limit)))
  :hints (("Goal" :in-theory (enable len)
           :do-not-induct t))))

(local (defthmd ts-logit-row-start-is-an-integer
  (implies (unsigned-byte-p 9 row) (integerp (* 512 row)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defun ts-logit-induct-over-mac-prefix (history prior pos)
  (if (endp history) (list prior pos)
    (ts-logit-induct-over-mac-prefix (cdr history) (ts-row-state-after prior (car history)) (1+ pos)))))

(defthmd ts-logit-mac-prefix-preserves-rows-before-their-first-column
  (let ((first (ts-row-edge-env (caar history) (cadar history) prior)))
    (implies (and (member-equal plane '(0 1)) (unsigned-byte-p 9 row)
                  (natp pos) (<= (+ pos (len history)) (* 512 row))
                  (implies (consp history)
                           (and (ts-head-clock-live-mac-p first) (equal (ts-head-clock-position first) pos)))
                  (ts-head-clock-uncanceled-window-p history prior pos))
             (and (ts-logit-ready-write-edges-p plane history prior)
                  (equal (ts-logit-last-written-lane plane row off history prior held) held))))
  :hints (("Goal" :induct (ts-logit-induct-over-mac-prefix history prior pos)
           :in-theory (union-theories '((:induction ts-logit-induct-over-mac-prefix))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2"
           :cases ((consp (cdr history)))
           :use (ts-logit-live-mac-window-head-and-tail ts-logit-live-mac-window-supplies-next-edge
                 (:instance ts-logit-nonempty-prefix-starts-before-its-end (limit (* 512 row)))
                 ts-logit-row-start-is-an-integer
                 (:instance ts-logit-mac-before-a-row-has-a-legal-nonmatching-write
                            (env (ts-row-edge-env (caar history) (cadar history) prior)))
                 (:instance ts-head-clock-live-next-position-advances-before-terminal
                            (rst (caar history)) (rx (cadar history))
                            (next-rst (caadr history)) (next-rx (cadadr history))))
           :expand ((ts-logit-ready-write-edges-p plane history prior)
                    (ts-logit-last-written-lane plane row off history prior held))
           :in-theory (union-theories '(ts-head-clock-state-after-uses-the-two-pin-bits
                                        natp car-cons cdr-cons (:e consp) (:e equal) (:e bitp) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((ts-logit-ready-write-edges-p plane history prior)
                    (ts-logit-last-written-lane plane row off history prior held))
           :in-theory (theory 'minimal-theory))))

(local (defthmd ts-logit-live-mac-window-starts-without-cancellation
  (implies (and (consp history) (ts-head-clock-uncanceled-window-p history prior pos))
           (equal (svex-eval (ts-control-cancel-form)
                             (ts-row-edge-env (caar history) (cadar history) prior))
                  0))
  :hints (("Goal" :expand ((ts-head-clock-uncanceled-window-p history prior pos))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd ts-logit-history-length-is-unchanged-by-zero-add
  (equal (+ 0 (len history)) (len history))))

(defthmd ts-logit-cleared-row-remains-zero-before-its-first-column
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) prior))
         (after-clear (ts-row-replay clears prior))
         (before-row (ts-row-replay earlier-mac after-clear)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears prior 0)
                  (member-equal plane '(0 1)) (unsigned-byte-p 9 row) (unsigned-byte-p 5 off)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0))
             (and (ts-logit-ready-write-edges-p plane earlier-mac after-clear)
                  (equal (ts-logit-memory-lane plane row off before-row) 0))))
  :hints (("Goal"
           :use ((:instance ts-logit-complete-fitted-clear-initializes-every-physical-row (history clears))
                 (:instance ts-head-entry-completing-the-live-clear-pass-enters-the-mac-scan
                            (history clears) (pos 0) (next-rst (caar earlier-mac)) (next-rx (cadar earlier-mac)))
                 (:instance ts-logit-live-mac-window-starts-without-cancellation
                            (history earlier-mac) (prior (ts-row-replay clears prior)) (pos 0))
                 (:instance ts-logit-mac-prefix-preserves-rows-before-their-first-column
                            (history earlier-mac) (prior (ts-row-replay clears prior)) (pos 0) (held 0))
                 (:instance ts-logit-memory-lane-is-its-last-physical-write
                            (history earlier-mac) (prior (ts-row-replay clears prior)) (probe row)))
           :in-theory (union-theories '(ts-logit-history-length-is-unchanged-by-zero-add
                                        (:e natp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd ts-logit-first-column-presents-the-cleared-zero-lanes
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) prior))
         (after-clear (ts-row-replay clears prior))
         (before (ts-row-replay earlier-mac after-clear))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (issue-env (ts-row-edge-env issue-rst issue-rx (ts-row-state-after after-read (list hold-rst hold-rx))))
         (row (svex-eval (ts-head-clock-field :row) read-env)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears prior 0)
                  (natp bit) (< bit 40) (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0)
                  (ts-head-clock-live-mac-p read-env)
                  (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                  (ts-head-clock-live-mac-p hold-env))
             (equal (4vec-part-select bit 1 (svex-eval (ts-logit-physical-output) issue-env)) 0)))
  :hints (("Goal"
           :use ((:instance ts-logit-cleared-row-remains-zero-before-its-first-column
                            (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))
                            (row (svex-eval (ts-head-clock-field :row)
                                            (ts-row-edge-env rst rx (ts-row-replay earlier-mac (ts-row-replay clears prior))))))
                 (:instance ts-logit-memory-lane-is-its-last-physical-write
                            (history earlier-mac) (prior (ts-row-replay clears prior))
                            (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))
                            (probe (svex-eval (ts-head-clock-field :row)
                                              (ts-row-edge-env rst rx (ts-row-replay earlier-mac (ts-row-replay clears prior))))))
                 (:instance ts-logit-mac-issue-lane-keeps-the-last-physical-write
                            (prefix earlier-mac) (prior (ts-row-replay clears prior)))
                 ts-sampler-visible-row-bit-is-in-the-selected-bank)
           :in-theory (union-theories '(ts-head-clock-live-mac-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd ts-logit-bus-components-fit-forty-bits
  (let ((word (svex-eval (ts-logit-physical-output) (ts-row-edge-env rst rx prior))))
    (and (4vec-p word)
         (unsigned-byte-p 40 (4vec->upper word))
         (unsigned-byte-p 40 (4vec->lower word))))
  :hints (("Goal" :use ts-logit-physical-output-is-the-joined-state-word
           :in-theory (e/d (4vec-concat bitops::unsigned-byte-p-of-logapp)
                            (svex-eval unsigned-byte-p logapp (tau-system)))
           :do-not-induct t))))

(local (defthmd ts-logit-nonzero-component-has-an-in-range-set-bit
  (let ((bit (bitops::logbitp-mismatch part 0)))
    (implies (and (unsigned-byte-p 40 part) (not (equal part 0)))
             (and (natp bit) (< bit 40) (logbitp bit part))))
  :hints (("Goal" :use ((:instance bitops::logbitp-mismatch-upper-bound-for-nonnegatives (a part) (b 0))
                         (:instance bitops::logbitp-mismatch-correct (a part) (b 0))
                         (:instance bitops::integer-length-when-less-than-exp (x part) (y 40)))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (bitops::logbitp-mismatch bitops::logbitp-mismatch-correct
                            bitops::logbitp-mismatch-upper-bound-for-nonnegatives
                            bitops::integer-length-when-less-than-exp))
           :do-not-induct t))))

(local (defun ts-logit-witness-nonzero-bit (word)
  (bitops::logbitp-mismatch (if (equal (4vec->upper word) 0)
                               (4vec->lower word)
                             (4vec->upper word))
                           0)))

(local (defthmd ts-logit-part-select-samples-both-component-bits
  (implies (natp bit)
           (and (equal (4vec->upper (4vec-part-select bit 1 word))
                       (acl2::bool->bit (logbitp bit (4vec->upper word))))
                (equal (4vec->lower (4vec-part-select bit 1 word))
                       (acl2::bool->bit (logbitp bit (4vec->lower word))))))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val bitops::loghead-1-of-logtail)
                                  (loghead logtail logbitp (tau-system)))
           :do-not '(generalize eliminate-destructors)
           :do-not-induct t))))

(local (defthmd ts-logit-nonzero-word-has-a-nonzero-lane
  (let ((bit (ts-logit-witness-nonzero-bit word)))
    (implies (and (4vec-p word) (unsigned-byte-p 40 (4vec->upper word))
                  (unsigned-byte-p 40 (4vec->lower word)) (not (equal word 0)))
             (and (natp bit) (< bit 40) (not (equal (4vec-part-select bit 1 word) 0)))))
  :hints (("Goal" :cases ((equal (4vec->upper word) 0))
           :use ((:instance ts-logit-nonzero-component-has-an-in-range-set-bit (part (4vec->upper word)))
                 (:instance ts-logit-nonzero-component-has-an-in-range-set-bit (part (4vec->lower word)))
                 (:instance ts-logit-part-select-samples-both-component-bits
                            (bit (ts-logit-witness-nonzero-bit word)))
                 (:instance 4vec-elim (x word)))
           :in-theory (union-theories '(ts-logit-witness-nonzero-bit 4vec-equal
                                        (:e 4vec->upper) (:e 4vec->lower) (:e acl2::bool->bit)
                                        acl2::bool->bit (:e unsigned-byte-p) (:e equal) (:e ifix) (:e 4vec))
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors)
           :do-not-induct t))))

(local (defthmd ts-logit-first-column-presents-a-defined-zero-word
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) prior))
         (after-clear (ts-row-replay clears prior))
         (before (ts-row-replay earlier-mac after-clear))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
         (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
         (word (svex-eval (ts-logit-physical-output) issue-env))
         (row (svex-eval (ts-head-clock-field :row) read-env)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears prior 0)
                  (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0)
                  (ts-head-clock-live-mac-p read-env)
                  (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                  (ts-head-clock-live-mac-p hold-env))
             (equal word 0)))
  :hints (("Goal"
           :use ((:instance ts-logit-bus-components-fit-forty-bits
                            (rst issue-rst) (rx issue-rx)
                            (prior (ts-row-state-after
                                    (ts-row-state-after (ts-row-replay earlier-mac (ts-row-replay clears prior)) (list rst rx))
                                    (list hold-rst hold-rx))))
                 (:instance ts-logit-nonzero-word-has-a-nonzero-lane
                            (word (svex-eval (ts-logit-physical-output)
                                             (ts-row-edge-env issue-rst issue-rx
                                               (ts-row-state-after
                                                (ts-row-state-after (ts-row-replay earlier-mac (ts-row-replay clears prior))
                                                                     (list rst rx))
                                                (list hold-rst hold-rx))))))
                 (:instance ts-logit-first-column-presents-the-cleared-zero-lanes
                            (bit (ts-logit-witness-nonzero-bit
                                  (svex-eval (ts-logit-physical-output)
                                     (ts-row-edge-env issue-rst issue-rx
                                       (ts-row-state-after
                                        (ts-row-state-after (ts-row-replay earlier-mac (ts-row-replay clears prior))
                                                             (list rst rx))
                                        (list hold-rst hold-rx))))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd ts-logit-first-column-issues-with-a-zero-physical-accumulator
  (let* ((clear-first (ts-row-edge-env (caar clears) (cadar clears) prior))
         (after-clear (ts-row-replay clears prior))
         (before (ts-row-replay earlier-mac after-clear))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx)))
         (hold-env (ts-row-edge-env hold-rst hold-rx after-read))
         (after-hold (ts-row-state-after after-read (list hold-rst hold-rx)))
         (issue-env (ts-row-edge-env issue-rst issue-rx after-hold))
         (after-issue (ts-row-state-after after-hold (list issue-rst issue-rx)))
         (acc (s14-public-register-key '("core" . "accumulator")))
         (row (svex-eval (ts-head-clock-field :row) read-env)))
    (implies (and (equal (len clears) 4096)
                  (ts-head-entry-clear-at-position-p clear-first 0)
                  (ts-head-entry-live-clear-window-p clears prior 0)
                  (bitp rst) (bitp rx) (bitp hold-rst) (bitp hold-rx) (bitp issue-rst) (bitp issue-rx)
                  (<= (len earlier-mac) (* 512 row))
                  (ts-head-clock-uncanceled-window-p earlier-mac after-clear 0)
                  (ts-head-clock-live-mac-p read-env)
                  (equal (svex-eval (ts-head-clock-field :age) read-env) 0)
                  (ts-head-clock-live-mac-p hold-env)
                  (ts-head-clock-live-mac-p issue-env))
             (equal (4vec-concat 64 (svex-env-lookup acc after-issue) 0) 0)))
  :hints (("Goal"
           :use (ts-logit-first-column-presents-a-defined-zero-word
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-replay earlier-mac (ts-row-replay clears prior)))
                            (next-rst hold-rst) (next-rx hold-rx) (field :age))
                 (:instance ts-head-clock-live-mac-advances-the-physical-cursor
                            (prior (ts-row-state-after (ts-row-replay earlier-mac (ts-row-replay clears prior))
                                                       (list rst rx)))
                            (rst hold-rst) (rx hold-rx) (next-rst issue-rst) (next-rx issue-rx) (field :age))
                 (:instance ts-logit-mac-issue-loads-the-physical-accumulator
                            (prior (ts-row-state-after
                                    (ts-row-state-after (ts-row-replay earlier-mac (ts-row-replay clears prior)) (list rst rx))
                                    (list hold-rst hold-rx)))
                            (rst issue-rst) (rx issue-rx)))
           :in-theory (union-theories '(ts-head-clock-model-next (:e unsigned-byte-p)
                                        (:e member-equal) (:e loghead) (:e binary-+) (:e equal)
                                        (:e 4vec-concat) (:e 4vec-sign-ext))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
