(in-package "SV")

(include-book "source-reference-cache-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-attention-cache-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; Match the causal cache key in an actual first-STEP trace to its
; earlier reference retirement, using the initial and remaining plans.

(defthmd s260-a-matching-source-compute-prefix-supplies-the-reference-running-conditions
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
           (s260-uncancelled-reference-compute-p pins edge rom s))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories
             '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel
               s260-uncancelled-reference-compute-p endp atom)
             (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use
             ((:instance s260-first-run-done-at-pair (p (car pins)))
              (:instance s260-binary-pin-is-a-pair (p (car pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-uncancelled-reference-compute-p pins edge rom s)
                    (s260-uncancelled-reference-compute-p (cdr pins) (1+ (nfix edge)) rom
                     (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))))
           :in-theory (union-theories '(s260-core-matches-running-model endp atom car-cons cdr-cons (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-plan-at-index-zero-has-every-key-scheduled-in-the-plan
  (implies (equal (nfix (acl2::tp-get :index s)) 0)
           (iff (s260-cache-key-in-remaining-plan-p addr s)
                (s260-cache-key-in-plan-p addr (acl2::tp-get :plan s))))
  :hints (("Goal" :expand ((s260-cache-key-in-plan-p addr (acl2::tp-get :plan s)))
           :in-theory (union-theories
             '(s260-cache-key-in-remaining-plan-p (:type-prescription acl2::tp-count)
               (:e binary-+) (:e unary--) acl2::unicity-of-0 acl2::commutativity-of-+ fix iff atom endp)
             (theory 'minimal-theory)))))

(defthmd s260-a-shorter-block-suffix-cannot-introduce-new-cache-stores
  (implies (and (integerp short) (integerp long) (<= short long)
                (s260-cache-key-in-block-suffix-p addr short block))
           (s260-cache-key-in-block-suffix-p addr long block))
  :hints (("Goal" :induct (s260-cache-key-in-block-suffix-p addr long block)
           :in-theory (e/d (s260-cache-key-in-block-suffix-p)
                           (acl2::tp-address acl2::tp-decode acl2::tp-count)))
          ("Subgoal *1/2" :cases ((equal short long)))))

(defthmd s260-no-cache-write-in-the-plan-implies-no-write-in-the-remaining-suffix
  (implies (not (s260-cache-key-in-plan-p addr (acl2::tp-get :plan s)))
           (not (s260-cache-key-in-remaining-plan-p addr s)))
  :hints (("Goal" :use (:instance s260-a-shorter-block-suffix-cannot-introduce-new-cache-stores
                         (block (car (acl2::tp-get :plan s)))
                         (short (- (acl2::tp-count (car (acl2::tp-get :plan s))) (nfix (acl2::tp-get :index s))))
                         (long (acl2::tp-count (car (acl2::tp-get :plan s)))))
           :expand ((s260-cache-key-in-plan-p addr (acl2::tp-get :plan s)))
           :in-theory (e/d (s260-cache-key-in-remaining-plan-p)
                           (acl2::tp-get acl2::tp-count s260-cache-key-in-block-suffix-p)))))

(defthmd s260-the-attention-cache-store-has-retired-when-the-first-plan-reaches-the-read
  (b* ((model (s260-reference-after-pins pins edge rom s)))
    (implies (and (s260-uncancelled-reference-compute-p pins edge rom s)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 count))
                  (equal (nfix (acl2::tp-get :index s)) 0)
                  (equal (acl2::tp-get :plan model) (acl2::m5d-remaining-plan pc ell pos limit))
                  (or (equal pc 43) (equal pc 51)) (natp pos) (s260-cache-address-p addr)
                  (equal (nth 1 addr) ell) (<= (nth 2 addr) pos)
                  (natp count) (< (nth 2 addr) count))
             (s260-reference-cache-key-written-p addr pins edge rom s)))
  :hints (("Goal" :use
            (s260-a-plan-at-index-zero-has-every-key-scheduled-in-the-plan
             s260-cache-logical-key-is-a-four-tuple
             (:instance s260-no-cache-write-in-the-plan-implies-no-write-in-the-remaining-suffix
              (s (s260-reference-after-pins pins edge rom s)))
             s260-scheduled-cache-key-is-written-when-its-store-leaves-the-plan
             s260-the-remaining-attention-plan-has-no-store-to-the-cache-key-it-reads
             (:instance s260-the-first-reference-plan-schedules-every-cache-key-in-the-tape
              (bank (car addr)) (ell (nth 1 addr)) (time (nth 2 addr)) (coord (nth 3 addr))))
           :in-theory (union-theories
              '(s260-cache-address-p unsigned-byte-p integer-range-p natp iff
                (:e expt) (:e equal) (:e consp) (:e integerp))
              (theory 'minimal-theory)))))

(local (defthmd s260-attention-cache-time-extent
  (implies (or (equal pc 43) (equal pc 51))
           (equal (acl2::m5d-pc-dim pc ell pos 1) (1+ (nfix pos))))
  :hints (("Goal" :cases ((equal pc 43))
           :in-theory (enable acl2::m5d-pc-dim acl2::m5d-layout acl2::m5d-source-block
             acl2::m5d-local-blocks acl2::m5d-region-blocks acl2::m5d-source-region
             acl2::tp-layer acl2::tp-rms acl2::tp-project acl2::tp-rope acl2::tp-attend acl2::tp-block
             nth nthcdr take) :do-not-induct t))))

(defthmd s260-source-attention-cache-read-is-causal
  (b* ((pc (nth 2 q)) (j (nth 5 q)) (pos (nth 8 q)))
    (implies (and (s14-progress-domain q) (or (equal pc 43) (equal pc 51)))
             (and (natp j) (natp pos) (<= j pos) (<= pos (nth 9 q)))))
  :hints (("Goal" :use (s260-source-legal-registers-identify-live-coordinates
                         (:instance s260-attention-cache-time-extent
                          (pc (nth 2 q)) (ell (nth 7 q)) (pos (nth 8 q))))
           :in-theory (union-theories
             '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p natp nfix
                (:e equal) (:e <) (:e binary-+))
             (theory 'minimal-theory)))))

(defthmd s260-the-last-position-is-preserved-by-a-matching-running-prefix
  (implies (and (acl2::tp-pins-p pins) (s260-core-matches-running-model prior fixed s rom)
                (s260-compute-segment-p pins prior fixed) (s260-model-without-cancel pins edge rom s))
           (equal (nth 9 (s260-saved-cursor (s260-state-after-pins pins prior fixed) fixed))
                  (nth 9 (s260-saved-cursor prior fixed))))
  :hints (("Goal" :induct (s260-compute-model-induct pins prior fixed edge rom s)
           :in-theory (union-theories
              '(s260-compute-model-induct acl2::tp-pins-p s260-compute-segment-p s260-model-without-cancel
                s260-state-after-pins s260-same-service-state endp atom)
              (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess) :cases ((consp (cdr pins))) :use
             ((:instance s260-first-run-done-at-pair (p (car pins)))
              (:instance s260-binary-pin-is-a-pair (p (car pins)))
              (:instance s260-a-live-clock-preserves-the-last-position (rx (cadar pins))))
           :expand ((acl2::tp-pins-p pins) (s260-compute-segment-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-state-after-pins pins prior fixed)
                    (s260-state-after-pins (cdr pins) (mv-nth 0 (s260-service-rise prior (car pins) fixed)) fixed))
           :in-theory (union-theories '(s260-same-service-state endp atom car-cons cdr-cons (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-a-matching-running-state-has-the-plan-of-its-source-coordinate
  (b* ((q (s260-saved-cursor prior fixed)))
    (implies (s260-core-matches-running-model prior fixed s rom)
             (equal (acl2::tp-get :plan s) (acl2::m5d-remaining-plan (nth 2 q) (nth 7 q) (nth 8 q) (nth 9 q)))))
  :hints (("Goal" :use
             ((:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
              (:instance s260-source-logical-coordinate-fields
                (q (s260-saved-cursor prior fixed)) (pc (nth 2 (s260-saved-cursor prior fixed)))
                (age (nth 3 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
                (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
                (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
                (limit (nth 9 (s260-saved-cursor prior fixed)))))
           :in-theory (union-theories '(s260-core-matches-running-model acl2::m5d-reference-cursor cons-equal)
                                     (theory 'minimal-theory)))))

(defthmd s260-matching-core-has-a-progress-domain-cursor
  (implies (s260-core-matches-running-model prior fixed s rom)
           (s14-progress-domain (s260-saved-cursor prior fixed)))
  :hints (("Goal" :in-theory (union-theories '(s260-core-matches-running-model) (theory 'minimal-theory)))))

(defthmd s260-attention-key-fields-are-causal-and-within-the-source-limit
  (b* ((q (s260-saved-cursor prior fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q))))
    (implies (and (s260-core-matches-running-model prior fixed s rom)
                  (or (equal pc 43) (equal pc 51)))
             (and (natp (nth 8 q)) (equal (nth 1 key) (nth 7 q))
                  (<= (nth 2 key) (nth 8 q)) (<= (nth 2 key) (nth 9 q)))))
  :hints (("Goal" :use
            (s260-matching-core-has-a-progress-domain-cursor
             (:instance s260-source-legal-registers-identify-live-coordinates (q (s260-saved-cursor prior fixed)))
             (:instance s260-source-attention-cache-read-is-causal (q (s260-saved-cursor prior fixed))))
           :in-theory (union-theories
             '(s260-attention-cache-key acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
               s260-run-nth-cons natp nfix (:e equal) (:e binary-+) (:e zp) car-cons cdr-cons)
             (theory 'minimal-theory)))))

(defthmd s260-match-from-the-first-plan-forces-the-attention-key-to-have-a-store
  (b* ((ending (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom s))
       (q (s260-saved-cursor ending fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q))))
    (implies (and (acl2::tp-pins-p pins) (s260-compute-segment-p pins initial fixed)
                  (s260-model-without-cancel pins edge rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model ending fixed model rom)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan 0 count))
                  (equal (nfix (acl2::tp-get :index s)) 0)
                  (natp count) (equal (nth 9 (s260-saved-cursor initial fixed)) (1- count))
                  (or (equal pc 43) (equal pc 51)))
             (s260-reference-cache-key-written-p key pins edge rom s)))
  :hints (("Goal" :do-not '(preprocess) :cases ((equal (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)) 43)) :use
            ((:instance s260-the-last-position-is-preserved-by-a-matching-running-prefix (prior initial))
             (:instance s260-a-matching-source-compute-prefix-supplies-the-reference-running-conditions (prior initial))
             (:instance s260-live-source-attention-products-select-the-resolved-cache-key
              (prior (s260-state-after-pins pins initial fixed)) (s (s260-reference-after-pins pins edge rom s)) (rx 0))
             (:instance s260-live-reference-cache-keys-are-in-range
              (prior (s260-state-after-pins pins initial fixed)) (s (s260-reference-after-pins pins edge rom s)) (rx 0)
              (addr (s260-attention-cache-key (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))))
             (:instance s260-first-selected-read-is-a-member
              (bank (car (s260-attention-cache-key (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))))
              (addresses (s260-direct-read-addresses (acl2::m5d-inflight rom (s260-reference-after-pins pins edge rom s)))))
             (:instance s260-a-matching-running-state-has-the-plan-of-its-source-coordinate
              (prior (s260-state-after-pins pins initial fixed)) (s (s260-reference-after-pins pins edge rom s)))
             (:instance s260-attention-key-fields-are-causal-and-within-the-source-limit
              (prior (s260-state-after-pins pins initial fixed)) (s (s260-reference-after-pins pins edge rom s)))
             (:instance s260-the-attention-cache-store-has-retired-when-the-first-plan-reaches-the-read
              (addr (s260-attention-cache-key (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))
                      (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed))))
              (pc (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))
              (ell (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))
              (pos (nth 8 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))
              (limit (nth 9 (s260-saved-cursor (s260-state-after-pins pins initial fixed) fixed)))))
           :in-theory (union-theories
              '(s260-cache-address-p s260-attention-cache-key unsigned-byte-p integer-range-p natp member-equal
                s260-run-nth-cons (:e member-equal)
                (:e nfix) (:e bitp) (:e equal) (:e <) (:e binary-+) (:e unary--) (:e zp)
                car-cons cdr-cons cons-equal)
              (theory 'minimal-theory)))))

(defthmd stories260k-rtl-every-first-step-attention-read-has-an-earlier-store-to-its-cache-key
  (b* ((fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (q (s260-saved-cursor ending fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (consp (acl2::tp-get :plan model)) (or (equal pc 43) (equal pc 51)))
             (s260-reference-cache-key-written-p key segment (1+ owner) rom running)))
  :hints (("Goal" :use
           (stories260k-rtl-first-accepted-step-installs-the-reference-plan-and-clock-count
            s260-first-step-establishes-actual-model-agreement
            s260-first-step-keeps-the-controller-aligned-through-each-permitted-running-prefix
            (:instance s260-match-from-the-first-plan-forces-the-attention-key-to-have-a-store
             (pins segment) (edge (1+ (1+ (len history)))) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom (s260-reference-after-pins history 1 rom (acl2::tp-reset))))) (initial (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
             (count (len (acl2::tp-get :tape (s260-reference-after-pins history 1 rom (acl2::tp-reset)))))))
           :in-theory (union-theories
              '(s260-reference-coordinate s260-run-nth-cons natp (:type-prescription len)
                (:e bitp) (:e equal) (:e <) (:e binary-+) (:e unary--) (:e zp)
                car-cons cdr-cons cons-equal eql)
              (theory 'minimal-theory)))))
