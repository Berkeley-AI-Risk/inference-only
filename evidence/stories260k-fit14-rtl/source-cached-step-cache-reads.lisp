(in-package "SV")

(include-book "source-next-step-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-command-cache" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-first-step-attention-cache-argument" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; A plan starting at its uncached position schedules every new cache word.

(defthmd s260-a-cached-start-plan-schedules-every-new-cache-key
  (b* ((addr (list bank ell time coord)))
    (implies (and (member-equal bank '(:kc :vc)) (natp ell) (< ell 5)
                  (natp time) (natp start) (natp count) (<= start time) (< time (+ start count)) (natp coord) (< coord 32))
             (s260-cache-key-in-plan-p addr (acl2::tp-plan start count))))
  :hints (("Goal" :use
             ((:instance s260-every-cache-copy-block-contains-a-store-to-each-of-its-keys (pos time))
              (:instance s260-cache-key-in-member-block-occurs-in-the-plan
                (addr (list bank ell time coord)) (block (car (acl2::tp-attend ell time))) (plan (acl2::tp-plan start count)))
              s260-cache-copy-block-occurs-in-its-position-in-the-first-plan)
           :in-theory (disable s260-cache-key-in-plan-p s260-cache-key-in-block-suffix-p
                               acl2::tp-plan acl2::tp-attend acl2::tp-count))))

(defthmd s260-the-new-attention-cache-store-has-retired-when-a-cached-plan-reads-it
  (b* ((model (s260-reference-after-pins pins edge rom s)))
    (implies (and (s260-uncancelled-reference-compute-p pins edge rom s)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0)
                  (equal (acl2::tp-get :plan model) (acl2::m5d-remaining-plan pc ell pos limit))
                  (or (equal pc 43) (equal pc 51)) (natp pos) (s260-cache-address-p addr)
                  (equal (nth 1 addr) ell) (<= (nth 2 addr) pos)
                  (natp start) (natp count) (<= start (nth 2 addr)) (< (nth 2 addr) (+ start count)))
             (s260-reference-cache-key-written-p addr pins edge rom s)))
  :hints (("Goal" :use
            (s260-a-plan-at-index-zero-has-every-key-scheduled-in-the-plan
             s260-cache-logical-key-is-a-four-tuple
             (:instance s260-no-cache-write-in-the-plan-implies-no-write-in-the-remaining-suffix
              (s (s260-reference-after-pins pins edge rom s)))
             s260-scheduled-cache-key-is-written-when-its-store-leaves-the-plan
             s260-the-remaining-attention-plan-has-no-store-to-the-cache-key-it-reads
             (:instance s260-a-cached-start-plan-schedules-every-new-cache-key
              (bank (car addr)) (ell (nth 1 addr)) (time (nth 2 addr)) (coord (nth 3 addr))))
           :in-theory (union-theories
              '(s260-cache-address-p unsigned-byte-p integer-range-p natp iff
                (:e expt) (:e equal) (:e consp) (:e integerp))
              (theory 'minimal-theory)))))

; A matched computation reaches a new attention operand only after its store.

(defthmd s260-match-from-a-cached-plan-forces-new-attention-keys-to-have-a-store
  (b* ((ending (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom s))
       (q (s260-saved-cursor ending fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q))))
    (implies (and (acl2::tp-pins-p pins) (s260-compute-segment-p pins initial fixed)
                  (s260-model-without-cancel pins edge rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model ending fixed model rom)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0)
                  (natp start) (natp count) (<= start (nth 2 key))
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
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
             (:instance s260-the-new-attention-cache-store-has-retired-when-a-cached-plan-reads-it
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

; On launch, every previously cached bit still matches its reference entry.

(defthmd s260-reference-launch-preserves-the-cache-count-and-ram
 (b* ((a (s260-nonrunning-actions s)) ((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
   (implies (and (not (acl2::tp-get :plan s)) (eql (nth 1 a) 1))
     (and (equal (acl2::tp-get :cached next) (acl2::tp-get :cached s))
          (equal (acl2::tp-get :ram next) (acl2::tp-get :ram s)))))
 :hints (("Goal" :cases ((acl2::tp-get :tx s) (car (acl2::tp-packet (nth 6 (acl2::tp-get :rx s)) (acl2::tp-get :partial s))))
     :in-theory (union-theories '(s260-reference-coordinate nfix (:e nfix) (:e integerp) (:e <) (:e unary--) commutativity-of-+ unicity-of-0 fix (:type-prescription len) s260-tape-after-command s260-legal-frame-kind s260-nonrunning-view s260-nonrunning-inputs s260-nonrunning-frame
            s260-nonrunning-actions s260-nonrunning-effects s260-nonrunning-reply s260-command-next-length
            s260-reference-actions s260-reference-reply-kind s260-packet-kind-p s14-ref-clear-step
            acl2::tp-cycle acl2::tp-dispatch s260-reference-get-after-reply s260-reference-get-after-set
            s260-no-byte-keeps-prefix s260-packet-has-two-values s260-returned-frame-empties-prefix s260-append-length-and-shape (:e acl2::tp-get) (:e acl2::tp-token) (:e acl2::tp-kind)
            mv-nth nth (:e zp) (:e binary-+) (:e eql) eql (:e equal) (:e len) member-equal
            (:e cdr) (:e car) (:e member-equal) (:e endp) (:e atom) car-cons cdr-cons endp atom binary-append
            (:type-prescription len) len (:e not)) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s260-an-accepted-warm-step-preserves-its-initial-cache-bit-agreement
  (b* ((fixed (s260-source-configuration))
       ((mv next & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv model & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (bitp rx) (s260-command-state-with-cache-p prior fixed s g)
                  (equal (nth 1 (s260-nonrunning-actions s)) 1)
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (equal (s260-cached-key-bit-matches addr plane next model)
                    (s260-cached-key-bit-matches addr plane prior s))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-launch-preserves-the-cache-count-and-ram
                 s260-a-parked-edge-preserves-the-cache-bit
                 (:instance s260-parked-work-is-silent (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-command-state-with-cache-p s260-cached-key-bit-matches
                         s260-reference-cache-bit s260-cache-key-bit-agrees eql)
                                      (theory 'minimal-theory)))))

; At a reached cache read, either the initial invariant or a correct store supplies the bit.

(defthmd s260-matched-cached-plan-has-the-correct-bit-for-every-attention-cache-fetch
  (b* ((fixed (s260-source-configuration))
       (ending (s260-state-after-pins pins initial fixed))
       (model (s260-reference-after-pins pins edge rom s))
       (q (s260-saved-cursor ending fixed)) (pc (nth 2 q))
       (key (s260-attention-cache-key pc (nth 4 q) (nth 5 q) (nth 6 q) (nth 7 q)))
       (start (nfix (acl2::tp-get :cached s))))
    (implies (and (s260-matching-running-prefix-p pins initial fixed edge rom s)
                  (s260-core-matches-running-model initial fixed s rom)
                  (s260-core-matches-running-model ending fixed model rom)
                  (equal (acl2::tp-get :plan s) (acl2::tp-plan start count))
                  (equal (nfix (acl2::tp-get :index s)) 0) (natp count)
                  (equal (nth 9 (s260-saved-cursor initial fixed)) (1- (+ start count)))
                  (or (equal pc 43) (equal pc 51))
                  (s260-cache-address-p key) (natp plane) (< plane 16)
                  (s260-cached-key-bit-matches key plane initial s))
             (s260-cache-key-bit-agrees key plane ending model)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-match-from-a-cached-plan-forces-new-attention-keys-to-have-a-store
                   (fixed (s260-source-configuration)) (start (nfix (acl2::tp-get :cached s))))
                 (:instance stories260k-rtl-correct-retirements-preserve-cache-bits-and-establish-agreement-at-every-written-key
                   (prior initial)
                   (addr (s260-attention-cache-key (nth 2 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                           (nth 4 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                           (nth 5 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                           (nth 6 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))
                           (nth 7 (s260-saved-cursor (s260-state-after-pins pins initial (s260-source-configuration)) (s260-source-configuration)))))))
           :in-theory (union-theories '(s260-cached-key-bit-matches s260-matching-running-prefix-p iff natp
                         (:type-prescription nfix))
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-every-valid-cache-bit-matches-at-the-next-accepted-launch
  (b* ((fixed (s260-source-configuration))
       (rom (s260-trained-tensors))
       (finish-pin (list 1 finish-rx))
       (whole (append segment (list finish-pin)))
       (before-commit (s260-reference-after-pins segment origin rom running))
       ((mv & & commit) (acl2::tp-cycle finish-pin (+ origin (len segment)) rom before-commit))
       (after (s260-state-after-pins whole launched fixed))
       (ref (s260-reference-after-pins whole origin rom running))
       (edge (+ origin (len whole)))
       (before-next (s260-state-after-pins suffix after fixed))
       (model-before-next (s260-reference-after-pins suffix edge rom ref))
       (launch-edge (+ edge (len suffix)))
       (next-pin (list 1 next-rx))
       ((mv next & &) (s260-instrumented-rise before-next next-pin fixed))
       ((mv next-model & &) (acl2::tp-cycle next-pin launch-edge rom model-before-next)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx) commit
                  (s260-reference-running-input-p whole origin rom running)
                  (acl2::tp-pins-p suffix) (s260-before-accepted-step-p suffix edge rom ref)
                  (bitp next-rx) (equal (nth 1 (s260-nonrunning-actions model-before-next)) 1)
                  (s260-cache-address-p addr) (natp plane) (< plane 16))
             (s260-cached-key-bit-matches addr plane next next-model)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-next-command-prefix-establishes-the-warm-launch-context
                 s260-each-valid-cache-bit-matches-through-the-first-post-commit-command-prefix
                 (:instance s260-an-accepted-warm-step-preserves-its-initial-cache-bit-agreement
                   (rom (s260-trained-tensors)) (rx next-rx)
                   (edge (+ (+ origin (len (append segment (list (list 1 finish-rx))))) (len suffix)))
                   (prior (s260-state-after-pins suffix
                           (s260-state-after-pins (append segment (list (list 1 finish-rx)))
                                                  launched (s260-source-configuration))
                           (s260-source-configuration)))
                   (s (s260-reference-after-pins suffix (+ origin (len (append segment (list (list 1 finish-rx)))))
                         (s260-trained-tensors) (s260-reference-after-pins (append segment (list (list 1 finish-rx)))
                                                    origin (s260-trained-tensors) running)))
                   (g (s260-serializer-after-pins suffix
                         (s260-state-after-pins (append segment (list (list 1 finish-rx))) launched (s260-source-configuration))
                         (s260-source-configuration)
                         (s260-compute-ghost-after-pins (append segment (list (list 1 finish-rx)))
                           launched (s260-source-configuration) origin (s260-trained-tensors) running nil)))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
