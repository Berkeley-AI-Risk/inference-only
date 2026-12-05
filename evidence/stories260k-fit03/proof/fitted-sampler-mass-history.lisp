(in-package "SV")
(include-book "fitted-sampler-ram-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "kestrel/arithmetic-light/floor" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(local (acl2::set-slow-alist-action nil))

; Follow the selected physical row through an arbitrary intermediate prefix.
(defun ts-sampler-row-untouched-p (plane row history prior)
  (if (endp history) t
    (let* ((pins (car history))
           (env (ts-row-edge-env (car pins) (cadr pins) prior))
           (enable (svex-eval (ts-row-port-enable-form plane t) env))
           (base (svex-eval (ts-row-port-base-form plane t) env)))
      (and (not (and (eql enable 1) (equal (logtail 5 base) row)))
           (ts-sampler-row-untouched-p plane row (cdr history)
                                      (ts-row-state-after prior pins))))))

(defthmd ts-sampler-last-write-is-retained-through-untouched-row-history
  (implies (ts-sampler-row-untouched-p plane row history prior)
           (equal (ts-row-last-lane-write plane row off history prior held) held))
  :hints (("Goal" :induct (ts-sampler-row-untouched-p plane row history prior)
           :in-theory (union-theories '(ts-sampler-row-untouched-p ts-row-last-lane-write)
                                      (theory 'minimal-theory))
           :do-not '(preprocess generalize eliminate-destructors))))

(defthmd ts-sampler-row-matching-write-is-latest-through-untouched-history
  (let* ((env (ts-row-edge-env (car pins) (cadr pins) prior))
         (after (ts-row-state-after prior pins)))
    (implies (and (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                  (equal (logtail 5 (svex-eval (ts-row-port-base-form plane t) env)) row)
                  (ts-sampler-row-untouched-p plane row gap after))
             (equal (ts-row-last-lane-write plane row off (cons pins gap) prior held)
                    (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) env) 0))))
  :hints (("Goal" :use ((:instance ts-sampler-last-write-is-retained-through-untouched-row-history
                                   (history gap) (prior (ts-row-state-after prior pins))
                                   (held (4vec-concat 1
                                                      (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0))
                                                                 (ts-row-edge-env (car pins) (cadr pins) prior))
                                                      0))))
           :expand ((ts-row-last-lane-write plane row off (cons pins gap) prior held))
           :in-theory (union-theories '(car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-aligned-base-address-selects-the-row
  (implies (unsigned-byte-p 9 row)
           (equal (logtail 5 (* 32 row)) row))
  :hints (("Goal" :in-theory (enable logtail unsigned-byte-p))))

(defthmd ts-sampler-qualified-store-provides-a-ready-write
  (let* ((env (ts-row-edge-env (car pins) (cadr pins) prior))
         (after (ts-row-state-after prior pins)))
    (implies (and (bitp (car pins)) (bitp (cadr pins)) (unsigned-byte-p 9 row)
                  (equal (svex-eval (ts-row-port-enable-form plane t) env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) env) (* 32 row))
                  (ts-row-ready-writes plane gap after))
             (ts-row-ready-writes plane (cons pins gap) prior)))
  :hints (("Goal" :use ts-sampler-aligned-base-address-selects-the-row
           :expand ((ts-row-ready-writes plane (cons pins gap) prior))
           :in-theory (union-theories '(car-cons cdr-cons (:e consp) (:e bitp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-selected-ram-lane-reads-the-earlier-store
  (let* ((write-env (ts-row-edge-env (car write) (cadr write) first))
         (stored (ts-row-state-after first write))
         (before (ts-row-replay (cons write gap) first))
         (read-env (ts-row-edge-env rst rx before))
         (after-read (ts-row-state-after before (list rst rx))))
    (implies (and (bitp rst) (bitp rx) (bitp (car write)) (bitp (cadr write))
                  (member-equal plane '(0 1)) (unsigned-byte-p 9 row) (unsigned-byte-p 5 off)
                  (equal (svex-eval (ts-row-port-enable-form plane t) write-env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane t) write-env) (* 32 row))
                  (ts-sampler-row-untouched-p plane row gap stored)
                  (ts-row-ready-writes plane gap stored)
                  (equal (svex-eval (ts-row-port-enable-form plane nil) read-env) 1)
                  (equal (svex-eval (ts-row-port-base-form plane nil) read-env) (* 32 row)))
             (equal (svex-eval (ts-row-do-pin plane off)
                               (ts-row-edge-env next-rst next-rx after-read))
                    (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) write-env) 0))))
  :hints (("Goal" :use (ts-sampler-aligned-base-address-selects-the-row
                        (:instance ts-sampler-qualified-store-provides-a-ready-write
                                   (pins write) (prior first))
                        (:instance ts-row-do-pin-after-read-gives-the-last-physical-write
                                   (prefix (cons write gap)) (prior first))
                        (:instance ts-sampler-row-matching-write-is-latest-through-untouched-history
                                   (pins write) (prior first)
                                   (held (ts-row-state-lane plane row off first))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

; A selected mass write supplies each lane consumed by the later sampler read.
(defund ts-sampler-mass-row-window-p (plane row store gap read prior)
  (let* ((write-env (ts-row-edge-env (car store) (cadr store) prior))
         (stored (ts-row-state-after prior store))
         (before-read (ts-row-replay (cons store gap) prior))
         (read-env (ts-row-edge-env (car read) (cadr read) before-read)))
    (and (unsigned-byte-p 9 row)
         (bitp (car store)) (bitp (cadr store))
         (bitp (car read)) (bitp (cadr read))
         (ts-sampler-mass-store-selected-p write-env)
         (equal (svex-eval (ts-sampler-current-row-form) write-env) row)
         (ts-sampler-row-untouched-p plane row gap stored)
         (ts-row-ready-writes plane gap stored)
         (equal (svex-eval (ts-sampler-current-row-form) read-env) row)
         (equal (svex-eval (ts-row-port-enable-form plane nil) read-env) 1))))

(defthmd ts-sampler-window-read-uses-its-mass-store-data-pin
  (let* ((plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit))
         (write-env (ts-row-edge-env (car store) (cadr store) prior))
         (before-read (ts-row-replay (cons store gap) prior))
         (after-read (ts-row-state-after before-read (list (car read) (cadr read)))))
    (implies (and (natp bit) (< bit 40) (ts-sampler-mass-row-window-p plane row store gap read prior))
             (equal (svex-eval (ts-sampler-cumulative-data-bit bit) (ts-row-edge-env next-rst next-rx after-read))
                    (4vec-concat 1 (svex-eval (nth off (ts-row-contact-bits 32 plane "DI" 0)) write-env) 0))))
  :hints (("Goal" :use (ts-sampler-cumulative-bus-bit-is-the-fitted-ram-output
                        ts-sampler-visible-row-bit-is-in-the-selected-bank
                        (:instance ts-sampler-selected-mass-store-uses-both-physical-ports
                                   (plane (ts-sampler-row-bit-plane bit))
                                   (env (ts-row-edge-env (car store) (cadr store) prior)))
                        (:instance ts-sampler-current-row-is-the-fitted-read-address
                                   (plane (ts-sampler-row-bit-plane bit))
                                   (env (ts-row-edge-env (car read) (cadr read)
                                                         (ts-row-replay (cons store gap) prior))))
                        (:instance ts-sampler-selected-ram-lane-reads-the-earlier-store
                                   (rst (car read)) (rx (cadr read)) (write store) (first prior)
                                   (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))))
           :in-theory (union-theories '(ts-sampler-mass-row-window-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-window-read-captures-the-physical-mass-bus-bit
  (let* ((plane (ts-sampler-row-bit-plane bit))
         (off (ts-sampler-row-bit-offset bit))
         (write-env (ts-row-edge-env (car store) (cadr store) prior))
         (before-read (ts-row-replay (cons store gap) prior))
         (after-read (ts-row-state-after before-read (list (car read) (cadr read)))))
    (implies (and (natp bit) (< bit 40) (ts-sampler-mass-row-window-p plane row store gap read prior))
             (equal (svex-eval (ts-sampler-cumulative-data-bit bit) (ts-row-edge-env next-rst next-rx after-read))
                    (4vec-part-select off 1
                                      (if (equal plane 0)
                                          (svex-eval (ts-probability-observed-mass) write-env)
                                        0)))))
  :hints (("Goal" :use (ts-sampler-window-read-uses-its-mass-store-data-pin
                        ts-sampler-visible-row-bit-is-in-the-selected-bank
                        (:instance ts-sampler-selected-mass-store-uses-both-physical-ports
                                   (plane (ts-sampler-row-bit-plane bit))
                                   (env (ts-row-edge-env (car store) (cadr store) prior)))
                        (:instance ts-sampler-written-word-provides-the-data-port-lane
                                   (plane (ts-sampler-row-bit-plane bit)) (off (ts-sampler-row-bit-offset bit))
                                   (env (ts-row-edge-env (car store) (cadr store) prior))))
           :in-theory (union-theories '(ts-sampler-mass-row-window-p (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-high-mass-bits-are-clear
  (implies (and (natp bit) (<= 31 bit) (unsigned-byte-p 31 mass))
           (not (logbitp bit mass)))
  :hints (("Goal" :use ((:instance bitops::logbitp-of-loghead-split (pos bit) (size 31) (i mass))
                         (:instance acl2::loghead-identity (size 31) (i mass)))
           :in-theory (disable logbitp loghead acl2::loghead-identity)
           :do-not-induct t)))

(defthmd ts-sampler-bank-offset-selects-the-mass-bit
  (implies (and (natp bit) (< bit 40) (unsigned-byte-p 31 mass))
           (equal (4vec-part-select (ts-sampler-row-bit-offset bit) 1
                                     (if (equal (ts-sampler-row-bit-plane bit) 0) mass 0))
                  (4vec-part-select bit 1 mass)))
  :hints (("Goal" :cases ((< bit 32)) :use ts-sampler-high-mass-bits-are-clear
           :in-theory (e/d (ts-sampler-row-bit-plane ts-sampler-row-bit-offset
                            4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                            2vec-p 2vec->val bitops::logbitp-of-loghead-split bitops::logbitp-of-logtail
                            unsigned-byte-p integer-range-p)
                           (ash expt floor mod logbitp loghead logtail logapp)))
          (acl2::logbitp-reasoning :prune-examples nil)))

(defthmd ts-sampler-lookup-mass-reaches-the-cumulative-scan-bit
  (let* ((env (ts-row-edge-env rst rx prior))
         (after-lookup (ts-row-state-after prior (list rst rx)))
         (index (logtail 8 (loghead 40 (- best score))))
         (model-mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))
         (plane (ts-sampler-row-bit-plane bit))
         (before-read (ts-row-replay (cons store gap) after-lookup))
         (after-read (ts-row-state-after before-read (list (car read) (cadr read)))))
    (implies (and (bitp rst) (bitp rx) (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
                  (<= (logext 40 score) (logext 40 best))
                  (equal (svex-eval (ts-probability-difference-var) env) index)
                  (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1)
                  (natp bit) (< bit 40)
                  (ts-sampler-mass-row-window-p plane row store gap read after-lookup))
             (equal (svex-eval (ts-sampler-cumulative-data-bit bit)
                               (ts-row-edge-env next-rst next-rx after-read))
                    (4vec-part-select bit 1 model-mass))))
  :hints (("Goal" :use ((:instance ts-fitted-probability-lookup-returns-the-signed-score-mass
                                    (next-rst (car store)) (next-rx (cadr store)))
                        (:instance ts-sampler-window-read-captures-the-physical-mass-bus-bit
                                   (prior (ts-row-state-after prior (list rst rx))))
                        (:instance ts-sampler-bank-offset-selects-the-mass-bit
                                   (mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))))
           :in-theory (union-theories '(ts-sampler-mass-row-window-p ts-sampler-mass-store-selected-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

; Pack the 40 returned lanes on that same execution.
(defun ts-sampler-cumulative-data-terms (n bit)
  (if (zp n) nil
    (cons (ts-sampler-cumulative-data-bit bit)
          (ts-sampler-cumulative-data-terms (1- n) (1+ (nfix bit))))))

(defun ts-sampler-lane-list-matches-value (terms bit word env)
  (if (endp terms) t
    (and (equal (svex-eval (car terms) env) (4vec-part-select bit 1 word))
         (ts-sampler-lane-list-matches-value (cdr terms) (1+ (nfix bit)) word env))))

(defthmd ts-sampler-packed-lanes-are-the-corresponding-word-slice
  (implies (and (natp bit) (ts-sampler-lane-list-matches-value terms bit word env))
           (equal (svex-eval (ts-row-pack-bits terms) env)
                  (4vec-part-select bit (len terms) word)))
  :hints (("Goal" :induct (ts-sampler-lane-list-matches-value terms bit word env)
           :in-theory (e/d (ts-sampler-lane-list-matches-value ts-row-pack-bits ts-row-eval-concat-one-lane
                            ts-row-split-four-valued-slice ts-row-empty-slice ts-row-eval-of-integer)
                           (svex-eval svex-eval-of-svex-call svex-eval-when-fncall 4vec-part-select 4vec-concat)))
          ("Subgoal *1/2" :use ((:instance ts-row-split-four-valued-slice
                                              (start bit) (width (+ 1 (len (cdr terms)))))))))

(defthmd ts-sampler-cumulative-data-width-is-the-requested-width
  (equal (len (ts-sampler-cumulative-data-terms n bit)) (nfix n))
  :hints (("Goal" :induct (ts-sampler-cumulative-data-terms n bit)
           :in-theory (e/d (ts-sampler-cumulative-data-terms) (ts-sampler-cumulative-data-bit)))))

(defund ts-sampler-lookup-matches-scores-p (best score rst rx prior)
  (let* ((env (ts-row-edge-env rst rx prior))
         (index (logtail 8 (loghead 40 (- best score)))))
    (and (bitp rst) (bitp rx) (unsigned-byte-p 40 best) (unsigned-byte-p 40 score)
         (<= (logext 40 score) (logext 40 best))
         (equal (svex-eval (ts-probability-difference-var) env) index)
         (equal (svex-eval (ts-probability-contact 0 "CE" nil) env) 1))))

(defthmd ts-sampler-mass-scan-lanes-match-the-looked-up-word
  (let* ((after-lookup (ts-row-state-after prior (list rst rx)))
         (model-mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))
         (before-read (ts-row-replay (cons store gap) after-lookup))
         (after-read (ts-row-state-after before-read (list (car read) (cadr read))))
         (out-env (ts-row-edge-env next-rst next-rx after-read)))
    (implies (and (natp n) (natp bit) (<= (+ bit n) 40)
                  (ts-sampler-lookup-matches-scores-p best score rst rx prior)
                  (ts-sampler-mass-row-window-p 0 row store gap read after-lookup)
                  (ts-sampler-mass-row-window-p 1 row store gap read after-lookup))
             (ts-sampler-lane-list-matches-value (ts-sampler-cumulative-data-terms n bit) bit model-mass out-env)))
  :hints (("Goal" :induct (ts-sampler-cumulative-data-terms n bit)
           :in-theory (e/d (ts-sampler-cumulative-data-terms ts-sampler-lane-list-matches-value)
                           (ts-sampler-cumulative-data-bit ts-sampler-lookup-matches-scores-p
                            ts-sampler-mass-row-window-p ts-row-state-after ts-row-replay ts-row-edge-env
                            acl2::ts-mass ts-sampler-row-bit-plane svex-eval exp-words (:e exp-words)))
           :do-not '(preprocess generalize eliminate-destructors))
          ("Subgoal *1/2" :use ts-sampler-lookup-mass-reaches-the-cumulative-scan-bit
           :in-theory (e/d (ts-sampler-cumulative-data-terms ts-sampler-lane-list-matches-value
                            ts-sampler-lookup-matches-scores-p ts-sampler-row-bit-plane)
                           (ts-sampler-cumulative-data-bit ts-sampler-mass-row-window-p
                            ts-row-state-after ts-row-replay ts-row-edge-env svex-eval acl2::ts-mass
                            exp-words (:e exp-words))))))

(defthmd ts-sampler-mass-row-window-requires-a-defined-word
  (implies (ts-sampler-mass-row-window-p plane row store gap read prior)
           (unsigned-byte-p 31
             (svex-eval (ts-probability-observed-mass) (ts-row-edge-env (car store) (cadr store) prior))))
  :hints (("Goal" :in-theory (union-theories '(ts-sampler-mass-row-window-p ts-sampler-mass-store-selected-p)
                                             (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd ts-sampler-logical-mass-fits-the-full-row-word
  (implies (and (ts-sampler-lookup-matches-scores-p best score rst rx prior)
                (ts-sampler-mass-row-window-p 0 row store gap read (ts-row-state-after prior (list rst rx))))
           (unsigned-byte-p 31 (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))
  :hints (("Goal" :use ((:instance ts-sampler-mass-row-window-requires-a-defined-word
                                   (plane 0) (prior (ts-row-state-after prior (list rst rx))))
                         (:instance ts-fitted-probability-lookup-returns-the-signed-score-mass
                                    (next-rst (car store)) (next-rx (cadr store))))
           :in-theory (union-theories '(ts-sampler-lookup-matches-scores-p) (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd ts-sampler-logical-mass-zero-extends-to-the-full-row-word
  (implies (unsigned-byte-p 31 word)
           (equal (4vec-part-select 0 40 word) word))
  :hints (("Goal" :in-theory (e/d (4vec-part-select 4vec-zero-ext 4vec-concat 4vec-rsh 4vec-shift-core
                                   2vec-p 2vec->val 2vec 4vec-p unsigned-byte-p integer-range-p)
                                  (loghead logtail)))))

(defthmd ts-fitted-cumulative-scan-consumes-the-mass-from-the-earlier-lookup
  (let* ((after-lookup (ts-row-state-after prior (list rst rx)))
         (model-mass (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))
         (before-read (ts-row-replay (cons store gap) after-lookup))
         (after-read (ts-row-state-after before-read (list (car read) (cadr read))))
         (out-env (ts-row-edge-env next-rst next-rx after-read)))
    (implies (and (ts-sampler-lookup-matches-scores-p best score rst rx prior)
                  (ts-sampler-mass-row-window-p 0 row store gap read after-lookup)
                  (ts-sampler-mass-row-window-p 1 row store gap read after-lookup))
             (equal (svex-eval (ts-row-pack-bits (ts-sampler-cumulative-data-terms 40 0)) out-env)
                    model-mass)))
  :hints (("Goal" :use ((:instance ts-sampler-mass-scan-lanes-match-the-looked-up-word (n 40) (bit 0))
                         ts-sampler-logical-mass-fits-the-full-row-word
                         (:instance ts-sampler-logical-mass-zero-extends-to-the-full-row-word
                                    (word (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words))))
                         (:instance ts-sampler-packed-lanes-are-the-corresponding-word-slice
                                    (terms (ts-sampler-cumulative-data-terms 40 0)) (bit 0)
                                    (word (acl2::ts-mass (logext 40 best) (logext 40 score) (exp-words)))
                                    (env (ts-row-edge-env next-rst next-rx
                                          (ts-row-state-after (ts-row-replay (cons store gap)
                                                              (ts-row-state-after prior (list rst rx)))
                                                              (list (car read) (cadr read)))))))
           :in-theory (union-theories '(ts-sampler-cumulative-data-width-is-the-requested-width
                                        (:e nfix) (:e natp) (:e binary-+) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
