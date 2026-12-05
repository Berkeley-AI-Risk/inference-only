; Carry the addressed word on the accepted tape through embedding and attention normalization to the first query projection.
(in-package "SV")
(include-book "fitted-trained-physical-tape-to-embedding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (include-book "trained-embedding" :dir :fit14-accepted :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil))
(local (defthmd acl2::ts-ing-lookup-token-after-update
 (equal (acl2::tp-get acl2::key (put-assoc-equal acl2::other acl2::val acl2::ram)) (if (equal acl2::key acl2::other) acl2::val (acl2::tp-get acl2::key acl2::ram)))
 :hints (("Goal" :induct (put-assoc-equal acl2::other acl2::val acl2::ram) :in-theory (enable acl2::tp-get)))))
(local (defthmd acl2::ts-ing-raw-token-read-after-embedding-or-token-write
 (and (equal (acl2::tp-read '(:token) (acl2::tp-write (list :x acl2::i) acl2::v acl2::ram) acl2::rom acl2::tape) (acl2::tp-read '(:token) acl2::ram acl2::rom acl2::tape))
      (equal (acl2::tp-read '(:token) (acl2::tp-write '(:token) acl2::v acl2::ram) acl2::rom acl2::tape) (ifix acl2::v)))
 :hints (("Goal" :in-theory (e/d (acl2::tp-read acl2::tp-write acl2::ts-ing-lookup-token-after-update) (acl2::tp-get)) :do-not-induct t))))
(local (defthmd acl2::ts-ing-first-original-position-block-performs-a-token-store
 (implies (natp acl2::pos)
  (equal (acl2::tp-run-plan (list (car (acl2::tp-position acl2::pos))) acl2::ram acl2::rom acl2::tape)
         (acl2::tp-write '(:token) (acl2::tp-read (list :tape acl2::pos) acl2::ram acl2::rom acl2::tape) acl2::ram)))
 :hints (("Goal" :expand ((:free (acl2::bl acl2::st) (acl2::tp-run-block 1 acl2::bl acl2::st acl2::rom acl2::tape)) (:free (acl2::bl acl2::st) (acl2::tp-run-block 0 acl2::bl acl2::st acl2::rom acl2::tape)))
   :in-theory (e/d (acl2::tp-position acl2::tp-block acl2::tp-run-plan acl2::tp-run-block acl2::tp-count acl2::tp-product acl2::tp-decode acl2::tp-transaction acl2::tp-loop-env
          acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-value acl2::tp-get) (acl2::tp-layers acl2::tp-read acl2::tp-write)) :do-not-induct t))))
(local (defthmd acl2::ts-ing-tape-read-is-the-original-list-value
 (equal (acl2::tp-read (list :tape acl2::pos) acl2::ram acl2::rom acl2::tape) (ifix (nth acl2::pos acl2::tape))) :hints (("Goal" :in-theory (enable acl2::tp-read)))))

(local (defthmd acl2::ts-ing-first-original-position-block-receives-the-addressed-tape-value
 (implies (natp acl2::pos)
  (equal (acl2::tp-read '(:token) (acl2::tp-run-plan (list (car (acl2::tp-position acl2::pos))) acl2::ram acl2::rom acl2::tape) acl2::rom acl2::tape)
         (ifix (nth acl2::pos acl2::tape))))
 :hints (("Goal" :in-theory (e/d (acl2::ts-ing-first-original-position-block-performs-a-token-store
                    acl2::ts-ing-tape-read-is-the-original-list-value acl2::ts-ing-raw-token-read-after-embedding-or-token-write)
                     (acl2::tp-position acl2::tp-run-plan acl2::tp-read acl2::tp-write)) :do-not-induct t))))

(local (defthmd acl2::ts-ing-vector-after-write
 (equal (acl2::tp-read (list :x acl2::q) (acl2::tp-write (list :x acl2::i) acl2::v acl2::ram) acl2::rom acl2::tape)
   (if (equal acl2::q acl2::i) (ifix acl2::v) (acl2::tp-read (list :x acl2::q) acl2::ram acl2::rom acl2::tape)))
 :hints (("Goal" :in-theory (e/d (acl2::tp-read acl2::tp-write acl2::ts-ing-lookup-token-after-update) (acl2::tp-get)) :do-not-induct t))))
(local (defthmd acl2::ts-ing-integer-read (integerp (acl2::tp-read acl2::addr acl2::ram acl2::rom acl2::tape)) :hints (("Goal" :in-theory (enable acl2::tp-read)))))
(local (defthmd acl2::ts-ing-range
 (implies (and (posp acl2::n) (natp acl2::i) (natp acl2::q)) (and (natp (1- acl2::n)) (natp (1+ acl2::i)) (equal (+ (1+ acl2::i) (1- acl2::n)) (+ acl2::i acl2::n))
   (equal (and (<= acl2::i acl2::q) (< acl2::q (+ acl2::i acl2::n))) (or (equal acl2::i acl2::q) (and (<= (1+ acl2::i) acl2::q) (< acl2::q (+ acl2::i acl2::n)))))))
 :hints (("Goal" :in-theory (enable posp natp)))))
(local (defthmd acl2::ts-ing-span
 (let* ((acl2::token (acl2::tp-read '(:token) acl2::ram acl2::rom acl2::tape)) (acl2::out (acl2::s14-reference-span acl2::n acl2::i (acl2::s14-embedding-block acl2::pos) acl2::ram acl2::rom acl2::tape)))
  (implies (and (natp acl2::n) (natp acl2::i) (natp acl2::q))
   (equal (acl2::tp-read (list :x acl2::q) acl2::out acl2::rom acl2::tape)
     (if (and (<= acl2::i acl2::q) (< acl2::q (+ acl2::i acl2::n))) (acl2::tp-read (list :rom :emb 0 acl2::token acl2::q) acl2::ram acl2::rom acl2::tape) (acl2::tp-read (list :x acl2::q) acl2::ram acl2::rom acl2::tape)))))
 :hints (("Goal" :induct (acl2::s14-reference-span acl2::n acl2::i (acl2::s14-embedding-block acl2::pos) acl2::ram acl2::rom acl2::tape)
   :in-theory (union-theories '((:induction acl2::s14-reference-span) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (acl2::ts-ing-range acl2::s14-embed-tx-address-and-value-at-an-arbitrary-lane)
     :expand ((acl2::s14-reference-span acl2::n acl2::i (acl2::s14-embedding-block acl2::pos) acl2::ram acl2::rom acl2::tape))
     :cases ((equal acl2::i acl2::q))
     :in-theory (union-theories '(acl2::ts-ing-raw-token-read-after-embedding-or-token-write acl2::ts-ing-vector-after-write
        acl2::s14-projection-read-fixed-weight acl2::ts-ing-integer-read ifix natp posp zp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((acl2::s14-reference-span acl2::n acl2::i (acl2::s14-embedding-block acl2::pos) acl2::ram acl2::rom acl2::tape))
      :in-theory (union-theories '(natp zp) (theory 'minimal-theory))))))


(local (defthmd acl2::ts-ing-model-layout
 (let* ((acl2::rom (acl2::stories260k-fixed-rom)) (acl2::intake (acl2::tp-run-plan (list (car (acl2::tp-position acl2::pos))) acl2::ram acl2::rom acl2::tape)))
  (equal (acl2::tp-run-plan (take 2 (acl2::tp-position acl2::pos)) acl2::ram acl2::rom acl2::tape)
         (acl2::s14-reference-span 64 0 (acl2::s14-embedding-block acl2::pos) acl2::intake acl2::rom acl2::tape)))
 :hints (("Goal" :use (acl2::s14-embedding-has-64-coordinates (:instance acl2::s14-reference-span-is-the-m1-block-suffix (acl2::block (acl2::s14-embedding-block acl2::pos)) (acl2::n 64)
    (acl2::ram (acl2::tp-run-plan (list (car (acl2::tp-position acl2::pos))) acl2::ram (acl2::stories260k-fixed-rom) acl2::tape)) (acl2::rom (acl2::stories260k-fixed-rom))))
  :expand ((:free (acl2::v) (take 2 acl2::v)) (:free (acl2::v) (take 1 acl2::v)))
  :in-theory (e/d (acl2::s14-embedding-block acl2::tp-run-plan)
   (acl2::s14-embedding-has-64-coordinates acl2::tp-position acl2::tp-run-block acl2::tp-count acl2::tp-read acl2::s14-reference-span acl2::s14-reference-span-is-the-m1-block-suffix
     acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)))
  :do-not '(preprocess) :do-not-induct t))))
(local (defthmd acl2::ts-ing-executing-the-first-two-blocks-computes-the-embedding
 (let ((acl2::rom (acl2::stories260k-fixed-rom)))
 (implies (and (natp acl2::pos) (unsigned-byte-p 6 acl2::q))
  (equal (acl2::tp-read (list :x acl2::q) (acl2::tp-run-plan (take 2 (acl2::tp-position acl2::pos)) acl2::ram acl2::rom acl2::tape) acl2::rom acl2::tape)
         (acl2::tp-read (list :rom :emb 0 (ifix (nth acl2::pos acl2::tape)) acl2::q) acl2::ram acl2::rom acl2::tape))))
 :hints (("Goal" :use (acl2::ts-ing-model-layout
   (:instance acl2::ts-ing-first-original-position-block-receives-the-addressed-tape-value (acl2::rom (acl2::stories260k-fixed-rom)))
   (:instance acl2::ts-ing-span (acl2::n 64) (acl2::i 0) (acl2::ram (acl2::tp-run-plan (list (car (acl2::tp-position acl2::pos))) acl2::ram (acl2::stories260k-fixed-rom) acl2::tape)) (acl2::rom (acl2::stories260k-fixed-rom))))
   :in-theory (union-theories '(unsigned-byte-p integer-range-p natp acl2::ts-ing-first-original-position-block-performs-a-token-store
     acl2::tp-read (:e expt) (:e natp) (:e ifix) (:e binary-+) (:e car) (:e cdr) car-cons cdr-cons (:e equal))
    (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ing-legal-probe
 (implies (unsigned-byte-p 6 probe) (and (natp probe) (< probe 64)))
 :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))
(local (defthmd ts-ing-actual-widths
 (implies (ts-ed-entry-p pos limit pins prior) (natp pos))
 :hints (("Goal" :in-theory (enable ts-ed-entry-p natp unsigned-byte-p integer-range-p)))))
(local (fgl::def-fgl-thm ts-ing-realized-cell
 (implies (signed-byte-p 16 scalar) (and (unsigned-byte-p 16 (loghead 16 scalar)) (equal (logext 16 (loghead 16 scalar)) scalar)))
 :rule-classes nil))
(local (defthmd ts-ing-tape-id
 (implies (unsigned-byte-p 9 token) (equal (ifix token) token))))
(local (defthmd ts-ing-physical-word-agrees-with-the-ingest-program
 (let* ((e (ts-mp-state-at 520 pins prior)) (word (ts-x-word probe e)) (rom (acl2::stories260k-fixed-rom))
        (model (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram rom tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 6 probe)
           (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))
      (and (unsigned-byte-p 16 word) (equal (logext 16 word) (acl2::tp-read (list :x probe) model rom tape)))))
 :hints (("Goal" :use (ts-ing-actual-widths ts-ing-legal-probe
   ts-ti-the-520-clocks-from-a-live-tape-cell-through-embedding-deliver-its-complete-trained-vector
   (:instance acl2::ts-ing-executing-the-first-two-blocks-computes-the-embedding (acl2::q probe) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape))
   (:instance acl2::s14-real-token-ingest-leaves-every-x-coordinate-w10-and-a16 (acl2::q probe) (acl2::pos pos) (acl2::ram ram) (acl2::tape tape))
   (:instance ts-ing-realized-cell (scalar (acl2::tp-read (list :rom :emb 0 (nth pos tape) probe) ram (acl2::stories260k-fixed-rom) tape))))
  :in-theory (union-theories '(ts-ing-tape-id) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(defthmd ts-ing-the-physical-embedding-memory-agrees-with-the-original-two-position-blocks
 (let* ((after (ts-mp-state-at 520 pins prior)) (rom (acl2::stories260k-fixed-rom))
        (model (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram rom tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))
      (ts-ref-x-ram-agrees-p after model tape)))
 :hints (("Goal" :use ((:instance ts-ing-physical-word-agrees-with-the-ingest-program
    (probe (ts-ref-x-ram-agrees-p-witness (ts-mp-state-at 520 pins prior)
       (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram (acl2::stories260k-fixed-rom) tape) tape))))
   :in-theory (union-theories '(ts-ref-x-ram-agrees-p) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))

(local (defthmd ts-ing-cursor-fields
 (let ((s (ts-body-state env))) (and (equal (nth 0 s) (svex-eval (ts-launch-observe :busy) env))
     (equal (nth 1 s) (svex-eval (ts-launch-observe :fault) env)) (equal (nth 2 s) (svex-eval (ts-launch-observe :pc) env))
     (equal (nth 3 s) (svex-eval (ts-launch-observe :age) env))))
 :hints (("Goal" :in-theory (union-theories '(ts-body-state nth car-cons cdr-cons (:e car) (:e cdr) (:e endp) (:e consp) (:e zp)
    (:e binary-+) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ing-cursor-meets-the-input-type
 (implies (and (ts-midexp-cursor (ts-body-state env)) (equal (svex-eval (ts-control-cancel-form) env) 0))
   (and (ts-exp-inputs-ready-p env) (not (ts-exp-numeric-issue-p env))))
 :hints (("Goal" :use (ts-ing-cursor-fields ts-engine-op-is-the-program-opcode)
    :in-theory (union-theories '(ts-midexp-cursor ts-engine-op ts-exp-inputs-ready-p ts-exp-numeric-issue-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (fgl::def-fgl-thm ts-ing-no-lookup-bits
 (let ((i (loghead 10 i)) (pos (loghead 7 pos)) (limit (loghead 7 limit)))
  (implies (< i 520) (ts-midexp-cursor (ts-ed-coordinate i pos limit)))) :rule-classes nil))
(local (defthmd ts-ing-lookup-previous
 (implies (and (posp n) (<= n 520))
    (and (natp (1- n)) (unsigned-byte-p 10 (1- n)) (< (1- n) 520) (<= (1- n) 520) (equal (1+ (1- n)) n)))
 :hints (("Goal" :in-theory (enable posp natp unsigned-byte-p integer-range-p)))))
(local (defthmd ts-ing-lookup-step
 (implies (and (ts-ed-entry-p pos limit pins prior) (natp i) (< i 520) (<= i 520) (unsigned-byte-p 10 i)
       (ts-dual-lut-ready-p (ts-mp-state-at i pins prior)))
  (ts-dual-lut-ready-p (ts-row-state-after (ts-mp-state-at i pins prior) (nth i pins))))
 :hints (("Goal" :use (ts-ing-no-lookup-bits
      (:instance ts-ing-cursor-meets-the-input-type (env (ts-mp-env-at i pins prior)))
      (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks (n i))
      (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 520))
      (:instance ts-midexp-a-live-clock-with-no-exponential-issue-keeps-the-registered-lookup-idle (p (nth i pins)) (prior (ts-mp-state-at i pins prior))))
   :in-theory (union-theories '(ts-ed-entry-p ts-tailroot-state-p ts-mp-env-at acl2::loghead-identity (:e natp)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (defun ts-ing-count (n) (if (zp n) 0 (1+ (ts-ing-count (1- n))))))
(local (defthmd ts-ing-lookup
 (implies (and (ts-ed-entry-p pos limit pins prior) (ts-dual-lut-ready-p prior) (natp n) (<= n 520))
   (ts-dual-lut-ready-p (ts-mp-state-at n pins prior)))
 :hints (("Goal" :induct (ts-ing-count n) :in-theory (union-theories '((:induction ts-ing-count) natp zp) (theory 'minimal-theory)))
   ("Subgoal *1/2" :use (ts-ing-lookup-previous (:instance ts-ing-lookup-step (i (1- n))))
    :expand ((ts-mp-state-at n pins prior)) :in-theory (union-theories '(natp posp zp) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)
   ("Subgoal *1/1" :expand ((ts-mp-state-at 0 pins prior)) :in-theory (union-theories '(natp zp (:e zp) (:e equal)) (theory 'minimal-theory))))))
(local (defthmd ts-ing-normalization-entry
 (implies (and (ts-ed-entry-p pos limit pins prior) (ts-dual-lut-ready-p prior))
   (ts-midrms-aligned-p 2 0 0 pos limit (nth 520 pins) (ts-mp-state-at 520 pins prior)))
 :hints (("Goal" :use ((:instance ts-ing-lookup (n 520))
    (:instance ts-ed-one-entry-determines-the-tape-and-embedding-controller-through-all-520-clocks (n 520))
    (:instance ts-fp-the-safe-flag-predicate-reads-only-prior-registers (p (nth 520 pins)) (prior (ts-mp-state-at 520 pins prior))))
   :in-theory (union-theories '(ts-ed-entry-p ts-tailroot-state-p ts-ed-coordinate ts-midrms-aligned-p ts-midrms-coordinate ts-nc-coordinate
    (:e natp) (:e <) (:e binary-+) (:e member-equal) (:e equal)) (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))

(local (defthmd ts-ing-attention-normalization
 (let* ((after (ts-mp-state-at 10384 pins prior)) (model (ts-midframe-program 6 0 pos ram tape)))
  (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
       (ts-midrms-aligned-p 2 0 0 pos limit (nth 0 pins) prior) (ts-nc-live-window-p 10384 pins prior) (ts-ref-x-ram-agrees-p prior ram tape))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-matrix-aligned-p 10 0 0 0 0 pos limit (ts-mp-env-at 10384 pins prior))
       (ts-ff-frame-aux-p after) (ts-dual-lut-ready-p after))))
 :hints (("Goal" :use ((:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10384) (i 656))
       (:instance ts-sumlatch-the-gain-entry-register-contains-the-sum-of-the-original-squared-activations (pc 2) (ell 0))
       (:instance ts-midhist-the-10384-live-clocks-compute-all-trained-normalized-words-and-preserve-the-input-residual (pc 2) (ell 0)))
   :in-theory (union-theories '(ts-sumlatch-run-p ts-midrms-domain (:e unsigned-byte-p) (:e member-equal) (:e natp) (:e <) (:e equal) (:e binary-+))
   (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t))))
(local (include-book "std/lists/nth" :dir :system))
(defthmd ts-ing-the-10904-clocks-from-tape-intake-to-the-first-query-projection-produce-the-original-trained-input
 (let* ((rom (acl2::stories260k-fixed-rom))
        (embedded (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram rom tape))
        (model (ts-midframe-program 6 0 pos embedded tape)) (after (ts-mp-state-at 10904 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
        (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-dual-lut-ready-p prior)
        (ts-nc-live-window-p 10904 pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))
   (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-matrix-aligned-p 10 0 0 0 0 pos limit (ts-mp-env-at 10904 pins prior))
       (ts-ff-frame-aux-p after) (ts-dual-lut-ready-p after))))
 :hints (("Goal" :use (ts-ing-the-physical-embedding-memory-agrees-with-the-original-two-position-blocks ts-ing-normalization-entry
    (:instance ts-fo-a-live-window-contains-each-of-its-prefixes (n 10904) (i 520))
    (:instance ts-fi-an-uncancelled-clock-history-has-an-uncancelled-suffix (k 520) (n 10384))
    (:instance ts-ing-attention-normalization (pins (nthcdr 520 pins)) (prior (ts-mp-state-at 520 pins prior))
       (ram (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram (acl2::stories260k-fixed-rom) tape))))
   :in-theory (union-theories '(ts-ed-entry-p ts-ft-shifting-the-input-to-any-clock-preserves-the-fitted-state
      ts-ft-shifting-the-input-to-any-clock-preserves-its-observations acl2::nth-of-nthcdr (:e nfix) (:e natp) (:e <) (:e binary-+) (:e equal))
      (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
