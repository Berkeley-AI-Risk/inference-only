(in-package "SV")

(include-book "source-exponential-before-launch" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-exponential-running-request" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; Split a running trace at a pin boundary and identify the only two lookup sites.

(defthmd s260-exp-state-after-pins-appends
  (equal (s260-state-after-pins (append prefix suffix) prior fixed)
         (s260-state-after-pins suffix (s260-state-after-pins prefix prior fixed) fixed))
  :hints (("Goal" :induct (s260-state-after-pins prefix prior fixed)
           :in-theory (union-theories '(s260-state-after-pins binary-append endp atom car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-reference-after-pins-appends
  (implies (natp edge)
    (equal (s260-reference-after-pins (append prefix suffix) edge rom s)
           (s260-reference-after-pins suffix (+ edge (len prefix)) rom
             (s260-reference-after-pins prefix edge rom s))))
  :hints (("Goal" :induct (s260-reference-after-pins prefix edge rom s)
           :in-theory (union-theories '(s260-reference-after-pins binary-append endp atom len
                                         natp nfix fix (:type-prescription len) (:e binary-+)
                                         (:e <) (:e integerp) (:e equal)
                                         commutativity-of-+ associativity-of-+ acl2::commutativity-2-of-+ acl2::unicity-of-0 acl2::fold-consts-in-+
                                         car-cons cdr-cons)
                                       (theory 'minimal-theory)))))

(defthmd s260-exp-pins-p-prefix-and-suffix
  (equal (acl2::tp-pins-p (append prefix suffix))
         (and (acl2::tp-pins-p (list-fix prefix)) (acl2::tp-pins-p suffix)))
  :hints (("Goal" :induct (len prefix) :in-theory (enable acl2::tp-pins-p))))

(defthmd s260-exp-no-cancel-appends
  (implies (natp edge)
    (equal (s260-model-without-cancel (append prefix suffix) edge rom s)
           (and (s260-model-without-cancel prefix edge rom s)
                (s260-model-without-cancel suffix (+ edge (len prefix)) rom
                  (s260-reference-after-pins prefix edge rom s)))))
  :hints (("Goal" :induct (s260-reference-after-pins prefix edge rom s)
             :in-theory (union-theories '(s260-reference-after-pins s260-model-without-cancel binary-append endp atom len
                                         natp nfix fix (:type-prescription len) (:e binary-+)
                                         (:e <) (:e integerp) (:e equal)
                                         commutativity-of-+ associativity-of-+ acl2::commutativity-2-of-+ acl2::unicity-of-0 acl2::fold-consts-in-+
                                         car-cons cdr-cons)
                                       (theory 'minimal-theory)))))

(defthmd s260-exp-correct-earlier-retirements-pass-to-a-prefix
  (implies (s260-retired-results-agree (append prefix suffix) prior fixed edge rom s)
           (s260-retired-results-agree prefix prior fixed edge rom s))
  :hints (("Goal" :induct (s260-retired-results-agree prefix prior fixed edge rom s)
           :in-theory (union-theories '(s260-retired-results-agree binary-append endp atom car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-compute-prefix-and-suffix-are-permitted
  (implies (s260-compute-segment-p (append prefix suffix) prior fixed)
           (and (s260-compute-segment-p prefix prior fixed)
                (s260-compute-segment-p suffix (s260-state-after-pins prefix prior fixed) fixed)))
  :hints (("Goal" :induct (s260-state-after-pins prefix prior fixed)
           :in-theory (union-theories '(s260-state-after-pins s260-compute-segment-p s260-same-service-state
                                       binary-append endp atom car-cons cdr-cons
                                       acl2::consp-of-append)
                                     (theory 'minimal-theory)))))

(defun s260-exp-lookup-sites-match-p (instructions pc)
  (if (atom instructions) t
    (and (equal (eq (caar instructions) :lut)
                (or (equal (nfix pc) 48) (equal (nfix pc) 76)))
         (s260-exp-lookup-sites-match-p (cdr instructions) (1+ (nfix pc))))))

(defun s260-exp-induct-on-site-number (instructions pc n)
  (if (or (atom instructions) (zp n)) (list instructions pc)
    (s260-exp-induct-on-site-number (cdr instructions) (1+ (nfix pc)) (1- n))))

(defthmd s260-exp-checked-lookup-sites-match-indexed-instructions
  (implies (and (natp pc) (natp n) (< n (len instructions))
                (s260-exp-lookup-sites-match-p instructions pc))
           (equal (eq (car (nth n instructions)) :lut)
                  (or (equal (+ pc n) 48) (equal (+ pc n) 76))))
  :hints (("Goal" :induct (s260-exp-induct-on-site-number instructions pc n)
           :in-theory (enable s260-exp-lookup-sites-match-p))))

(defthmd s260-only-two-source-instructions-are-exponential-lookups
  (implies (and (natp pc) (< pc 104))
           (equal (equal (car (s260-address-instruction pc)) :lut)
                  (or (equal pc 48) (equal pc 76))))
  :hints (("Goal" :use ((:instance s260-exp-checked-lookup-sites-match-indexed-instructions
                         (instructions *s14-pc-insns*) (pc 0) (n pc)))
           :in-theory (union-theories '(s260-address-instruction (:e s260-exp-lookup-sites-match-p)
                                       (:e len) (:e binary-+) eq (:e eql) (:e nfix)
                                       unicity-of-0 natp fix)
                                     (theory 'minimal-theory)))))

; An active lookup is preceded immediately by its matching fetch clock.

(defthmd s260-reference-engine-reaches-age-one-only-from-age-zero
  (implies (and (natp (acl2::tp-get :age s))
                (equal (acl2::tp-get :age (mv-nth 0 (acl2::tp-engine rom s))) 1))
           (equal (acl2::tp-get :age s) 0))
  :hints (("Goal" :in-theory
           (e/d (acl2::tp-engine acl2::tp-reply s260-reference-get-after-set)
                (acl2::tp-get acl2::tp-decode acl2::tp-transaction acl2::tp-slot
                 acl2::tp-set acl2::tp-read acl2::tp-write))
           :do-not-induct t)))

(defthmd s260-running-reference-reaches-age-one-only-from-age-zero
  (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) (natp (acl2::tp-get :age s))
                  (equal (acl2::tp-get :age next) 1))
             (equal (acl2::tp-get :age s) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-validated-engine-has-a-plan
                 s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-reaches-age-one-only-from-age-zero
                   (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field eq (:e equal))
                                      (theory 'minimal-theory)))))


(defthmd s260-matched-clock-before-an-age-one-lookup-was-the-fetch-site
  (b* ((p (list 1 fetch-rx))
       ((mv next sample &) (s260-service-rise prior p fixed))
       ((mv model & &) (acl2::tp-cycle p edge rom s))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp fetch-rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p sample) (not (s260-reference-cancel-p s))
                  (equal (acl2::tp-get :age model) 1)
                  (equal (car (acl2::m5d-inflight rom model)) :lut))
             (and (equal (acl2::tp-get :age s) 0)
                  (or (equal (nth 2 q) 48) (equal (nth 2 q) 76))
                  (consp (acl2::tp-get :plan s))
                  (s260-core-matches-running-model next fixed model rom))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-running-reference-reaches-age-one-only-from-age-zero (rx fetch-rx))
                 (:instance s260-synchronized-intake-clock (rx fetch-rx))
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 (:instance s260-only-two-source-instructions-are-exponential-lookups
                   (pc (nth 2 (s260-saved-cursor prior fixed))))
                 (:instance stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode
                   (rx fetch-rx))
                 (:instance s260-model-transaction-names-its-instruction-op
                   (pc (nth 2 (s260-saved-cursor prior fixed))) (i (nth 4 (s260-saved-cursor prior fixed)))
                   (j (nth 5 (s260-saved-cursor prior fixed))) (k (nth 6 (s260-saved-cursor prior fixed)))
                   (ell (nth 7 (s260-saved-cursor prior fixed))) (pos (nth 8 (s260-saved-cursor prior fixed)))
                   (ram (acl2::tp-get :ram s)) (tape (acl2::tp-get :tape s)))
                 s260-validated-engine-has-a-plan)
           :in-theory (union-theories '(s260-core-matches-running-model s260-site-transaction-for-cursor
                                       (:e equal) (:e natp) (:e <) unsigned-byte-p integer-range-p natp)
                                      (theory 'minimal-theory)))))

; A following permitted edge implies the running controller is still aligned.

(defthmd s260-exp-model-remains-aligned-before-a-following-permitted-edge
  (implies
    (and (s260-core-matches-running-model prior fixed s rom)
         (acl2::tp-pins-p (append prefix (cons p tail)))
         (s260-compute-segment-p (append prefix (cons p tail)) prior fixed)
         (s260-model-without-cancel (append prefix (cons p tail)) edge rom s))
    (s260-core-matches-running-model
      (s260-state-after-pins prefix prior fixed) fixed
      (s260-reference-after-pins prefix edge rom s) rom))
  :hints (("Goal" :induct (s260-compute-model-induct prefix prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct
                                       s260-state-after-pins s260-reference-after-pins binary-append
                                       endp atom car-cons cdr-cons)
                                     (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-first-run-done-at-pair (p (car prefix))))
           :expand ((acl2::tp-pins-p (cons (car prefix) (append (cdr prefix) (cons p tail))))
                    (s260-compute-segment-p (cons (car prefix) (append (cdr prefix) (cons p tail))) prior fixed)
                    (s260-model-without-cancel (cons (car prefix) (append (cdr prefix) (cons p tail))) edge rom s)
                    (s260-state-after-pins prefix prior fixed)
                    (s260-reference-after-pins prefix edge rom s))
           :in-theory (union-theories '(binary-append s260-same-service-state acl2::consp-of-append
                                       endp atom (:e consp) (:e equal) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

; After correct earlier retirements, that fetch delivers known bits to the clamp.

(defthmd s260-the-reached-age-one-lookup-has-a-known-clamp-operand
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       (edge (+ (len segment) (1+ owner)))
       ((mv fetched & &) (s260-instrumented-rise ending (list 1 fetch-rx) fixed))
       ((mv & fetch &) (s260-service-rise ending (list 1 fetch-rx) fixed))
       ((mv after-fetch & &) (acl2::tp-cycle (list 1 fetch-rx) edge rom model))
       ((mv & wait &) (s260-instrumented-rise fetched (list 1 wait-rx) fixed)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running)
           (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
           (s260-core-matches-running-model ending fixed model rom)
           (bitp fetch-rx) (bitp wait-rx)
           (s260-compute-edge-permitted-p fetch) (not (s260-reference-cancel-p model))
           (equal (acl2::tp-get :age after-fetch) 1)
           (equal (car (acl2::m5d-inflight rom after-fetch)) :lut))
      (unsigned-byte-p 64 (s260-core-pin "arg0" wait))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-exponential-sites-supply-the-signed-reference-scalar-on-clock-two
                 (:instance s260-matched-clock-before-an-age-one-lookup-was-the-fetch-site
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors)) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (edge (+ (len segment) (1+ (1+ (len history))))))
                 (:instance s260-signed-scalar-word-decodes-to-its-reference-integer
                   (value (cadr (nth 0 (cadr (acl2::m5d-inflight (s260-trained-tensors) (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))))))))
           :in-theory (theory 'minimal-theory))))

(defthmd s260-exp-a-single-appended-edge-factors-the-running-prefix
  (b* ((all (append prefix (list p)))
       (at-prefix (s260-state-after-pins prefix prior fixed))
       (ref-at-prefix (s260-reference-after-pins prefix edge rom s))
       (pre (mv-nth 1 (s260-service-rise at-prefix p fixed))))
    (implies (and (acl2::tp-pins-p prefix) (natp edge)
                  (acl2::tp-pins-p all) (s260-compute-segment-p all prior fixed)
                  (s260-model-without-cancel all edge rom s))
             (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-compute-edge-permitted-p pre) (not (s260-reference-cancel-p ref-at-prefix))
                  (s260-compute-segment-p prefix prior fixed)
                  (s260-model-without-cancel prefix edge rom s))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-exp-pins-p-prefix-and-suffix (suffix (list p)))
                 (:instance s260-exp-no-cancel-appends (suffix (list p)))
                 (:instance s260-exp-compute-prefix-and-suffix-are-permitted (suffix (list p))))
           :expand ((acl2::tp-pins-p (list p))
                    (s260-compute-segment-p (list p) (s260-state-after-pins prefix prior fixed) fixed)
                    (s260-model-without-cancel (list p) (+ edge (len prefix)) rom
                      (s260-reference-after-pins prefix edge rom s))
                    (:free (q f) (s260-compute-segment-p nil q f))
                    (:free (e r st) (s260-model-without-cancel nil e r st))
                    (acl2::tp-pins-p nil))
           :in-theory (union-theories '(car-cons cdr-cons (:e endp) (:e atom) (:e consp) (:e equal))
                                     (theory 'minimal-theory)))))

(defthmd s260-exp-state-after-the-appended-pin
  (equal (s260-state-after-pins (append prefix (list p)) prior fixed)
         (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins prefix prior fixed) p fixed)))
  :hints (("Goal" :use ((:instance s260-exp-state-after-pins-appends (suffix (list p))))
           :in-theory (union-theories '(s260-state-after-pins (:e endp) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-exp-reference-after-the-appended-pin
  (implies (natp edge)
    (equal (s260-reference-after-pins (append prefix (list p)) edge rom s)
           (mv-nth 0 (acl2::tp-cycle p (+ edge (len prefix)) rom
                                     (s260-reference-after-pins prefix edge rom s)))))
  :hints (("Goal" :use ((:instance s260-exp-reference-after-pins-appends (suffix (list p))))
           :in-theory (union-theories '(s260-reference-after-pins (:e endp) (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s260-every-reached-lookup-request-receives-a-known-clamp-operand-after-fetch
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (pins (append prefix (list p)))
       (ending (s260-state-after-pins pins launched fixed))
       (model (s260-reference-after-pins pins (1+ owner) rom running))
       ((mv & pre &) (s260-instrumented-rise ending (list 1 wait-rx) fixed)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p prefix) (acl2::tp-pins-p pins) (s260-compute-segment-p pins launched fixed)
           (s260-model-without-cancel pins (1+ owner) rom running)
           (s260-retired-results-agree pins launched fixed (1+ owner) rom running)
           (bitp wait-rx)
           (equal (acl2::tp-get :age model) 1)
           (equal (car (acl2::m5d-inflight rom model)) :lut))
      (unsigned-byte-p 64 (s260-core-pin "arg0" pre))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-exp-model-remains-aligned-before-a-following-permitted-edge
                   (tail nil) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exp-a-single-appended-edge-factors-the-running-prefix
                   (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exp-correct-earlier-retirements-pass-to-a-prefix
                   (suffix (list p)) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-binary-pin-is-a-pair)
                 (:instance s260-the-reached-age-one-lookup-has-a-known-clamp-operand
                   (segment prefix) (fetch-rx (cadr p))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin s260-exp-reference-after-the-appended-pin
                                       (:e equal) (:e consp) (:e car) (:e cdr) (:e bitp) car-cons cdr-cons
                                       natp (:type-prescription len) nfix fix (:e binary-+)
                                       acl2::fold-consts-in-+ associativity-of-+ commutativity-of-+ acl2::commutativity-2-of-+
                                       eql)
                                      (theory 'minimal-theory)))))

(defun s260-exp-prefix-before-final-pin (pins)
  (if (atom (cdr pins)) nil
    (cons (car pins) (s260-exp-prefix-before-final-pin (cdr pins)))))

(defthmd s260-exp-prefix-before-final-pin-is-strictly-shorter
  (implies (consp pins)
           (< (len (s260-exp-prefix-before-final-pin pins)) (len pins)))
  :hints (("Goal" :induct (s260-exp-prefix-before-final-pin pins)
           :in-theory (enable s260-exp-prefix-before-final-pin len))))

(defthmd s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin
  (implies (and (true-listp pins) (consp pins))
           (equal (append (s260-exp-prefix-before-final-pin pins) (list (car (last pins)))) pins))
  :hints (("Goal" :induct (s260-exp-prefix-before-final-pin pins)
           :in-theory (enable s260-exp-prefix-before-final-pin last))))

(defthmd s260-exp-correct-pin-list-has-a-correct-shorter-prefix
  (implies (acl2::tp-pins-p pins)
           (and (true-listp pins)
                (acl2::tp-pins-p (s260-exp-prefix-before-final-pin pins))))
  :hints (("Goal" :induct (s260-exp-prefix-before-final-pin pins)
           :in-theory (enable s260-exp-prefix-before-final-pin acl2::tp-pins-p))))

(defthmd s260-exp-reference-after-an-empty-segment
  (implies (not (consp pins))
           (equal (s260-reference-after-pins pins edge rom s) s))
  :hints (("Goal" :in-theory (union-theories '(s260-reference-after-pins endp)
                                             (theory 'minimal-theory)))))

(defthmd s260-first-step-reference-starts-at-age-zero
  (b* ((ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) (1+ (len history)) rom ref)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx))
             (equal (acl2::tp-get :age running) 0)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-launch-context-from-reset
                 (:instance s260-reference-launch-tape-and-serial-prefix
                   (s (s260-reference-after-pins history 1 rom (acl2::tp-reset))) (edge (1+ (len history)))))
           :in-theory (union-theories '(s260-command-invariant eql) (theory 'minimal-theory)))))

(defthmd s260-every-reached-first-step-request-receives-a-known-clamp-operand
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment (1+ owner) rom running))
       ((mv & pre &) (s260-instrumented-rise ending (list 1 wait-rx) fixed)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
           (s260-model-without-cancel segment (1+ owner) rom running)
           (s260-retired-results-agree segment launched fixed (1+ owner) rom running)
           (bitp wait-rx)
           (equal (acl2::tp-get :age model) 1)
           (equal (car (acl2::m5d-inflight rom model)) :lut))
      (unsigned-byte-p 64 (s260-core-pin "arg0" pre))))
  :hints (("Goal" :do-not '(preprocess) :cases ((consp segment))
           :use ((:instance s260-first-step-reference-starts-at-age-zero (rom (s260-trained-tensors)))
                 (:instance s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin (pins segment))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix (pins segment))
                 (:instance s260-every-reached-lookup-request-receives-a-known-clamp-operand-after-fetch
                   (prefix (s260-exp-prefix-before-final-pin segment)) (p (car (last segment)))))
           :in-theory (union-theories '(s260-exp-reference-after-an-empty-segment
                                       endp atom (:e endp) (:e atom) (:e consp) (:e equal))
                                     (theory 'minimal-theory)))))

; Advance the exponential sample invariant on each permitted first-STEP clock.

(defthmd s260-exp-safe-observation-ignores-the-released-rx
  (equal (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
         (s260-exp-safe-sample-p (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-exponential-response-and-state-carry-checked
                 (:instance s260-registers-ignore-serial-denotes
                   (paths (s260-exponential-response-carry-paths)) (table (s260-instrumented-ports))
                   (before prior)))
           :in-theory (union-theories '(s260-exp-safe-sample-p s260-instrumented-rise s260-port-values s260-pin
                                       mv-nth (:e zp) (:e s260-exponential-response-carry-paths) (:e endp)
                                       cons-equal (:e car) (:e cdr) car-cons cdr-cons)
                                     (theory 'minimal-theory)))))

(defthmd s260-exponential-safety-across-one-permitted-binary-pin
  (b* ((fixed (s260-source-configuration))
       ((mv next sample &) (s260-instrumented-rise prior p fixed))
       ((mv & service &) (s260-service-rise prior p fixed))
       ((mv & before &) (s260-instrumented-rise prior '(1 1) fixed))
       ((mv & after &) (s260-instrumented-rise next '(1 1) fixed)))
    (implies (and (true-listp p) (equal (len p) 2) (equal (car p) 1) (bitp (cadr p))
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service) (s260-exp-safe-sample-p before)
                  (implies (and (equal (acl2::tp-get :age s) 1)
                                (equal (car (acl2::m5d-inflight rom s)) :lut))
                           (unsigned-byte-p 64 (s260-core-pin "arg0" sample))))
             (s260-exp-safe-sample-p after)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-binary-pin-is-a-pair
                 (:instance s260-exp-safe-observation-ignores-the-released-rx
                   (fixed (s260-source-configuration)) (rx (cadr p)))
                 (:instance stories260k-rtl-a-permitted-running-edge-preserves-exponential-safety
                   (rx (cadr p)) (next-rx 1)))
           :in-theory (union-theories '((:e equal) (:e bitp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-exponential-safety-is-preserved-at-an-appended-first-step-edge
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (all (append segment (list p)))
       (ending (s260-state-after-pins segment launched fixed))
       (after (s260-state-after-pins all launched fixed))
       ((mv & sampled-before &) (s260-instrumented-rise ending '(1 1) fixed))
       ((mv & sampled-after &) (s260-instrumented-rise after '(1 1) fixed)))
    (implies
      (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
           (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
           (acl2::tp-pins-p segment) (acl2::tp-pins-p all) (s260-compute-segment-p all launched fixed)
           (s260-model-without-cancel all (1+ owner) rom running)
           (s260-retired-results-agree all launched fixed (1+ owner) rom running)
           (s260-exp-safe-sample-p sampled-before))
      (s260-exp-safe-sample-p sampled-after)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-establishes-actual-model-agreement (rom (s260-trained-tensors)))
                 (:instance s260-exp-model-remains-aligned-before-a-following-permitted-edge
                   (prefix segment) (tail nil) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exp-a-single-appended-edge-factors-the-running-prefix
                   (prefix segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exp-correct-earlier-retirements-pass-to-a-prefix
                   (prefix segment) (suffix (list p)) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))
                   (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 s260-binary-pin-is-a-pair
                 (:instance s260-every-reached-first-step-request-receives-a-known-clamp-operand (wait-rx (cadr p)))
                 (:instance s260-exponential-safety-across-one-permitted-binary-pin
                   (prior (s260-state-after-pins segment (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))) (s260-source-configuration))) (s (s260-reference-after-pins segment (1+ (1+ (len history))) (s260-trained-tensors) (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))) (rom (s260-trained-tensors))))
           :in-theory (union-theories '(s260-exp-state-after-the-appended-pin
                                       natp (:type-prescription len) (:e binary-+) (:e <) (:e integerp)
                                       (:e equal) (:e consp) (:e car) (:e cdr) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defun s260-exp-induct-by-dropping-the-final-pin (pins)
  (declare (xargs :measure (len pins)
                  :hints (("Goal" :use (s260-exp-prefix-before-final-pin-is-strictly-shorter)))))
  (if (atom pins) nil (s260-exp-induct-by-dropping-the-final-pin (s260-exp-prefix-before-final-pin pins))))

(defthm stories260k-rtl-first-step-correct-retirements-preserve-exponential-safety-through-every-permitted-prefix
  (b* ((rom (s260-trained-tensors))
       (fixed (s260-source-configuration))
       (ref (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (owner (1+ (len history)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom ref))
       (ending (s260-state-after-pins segment launched fixed))
       ((mv & before-next &) (s260-instrumented-rise ending '(1 1) fixed)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions ref)) 1) (bitp rx)
                  (acl2::tp-pins-p segment) (s260-compute-segment-p segment launched fixed)
                  (s260-model-without-cancel segment (1+ owner) rom running)
                  (s260-retired-results-agree segment launched fixed (1+ owner) rom running))
             (s260-exp-safe-sample-p before-next)))
  :hints (("Goal" :induct (s260-exp-induct-by-dropping-the-final-pin segment)
           :in-theory (union-theories '(s260-exp-induct-by-dropping-the-final-pin atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :do-not '(preprocess)
           :use ((:instance stories260k-rtl-the-exponential-block-is-quiet-through-the-first-launch (rom (s260-trained-tensors)))
                 (:instance s260-empty-compute-prefix (h segment) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration)))) (fixed (s260-source-configuration))))
           :in-theory (union-theories '(s260-saved-exp-quiet-p s260-exp-quiet-sample-p atom endp)
                                     (theory 'minimal-theory)))
          ("Subgoal *1/2" :do-not '(preprocess)
           :use ((:instance s260-exp-pin-list-is-its-prefix-followed-by-the-final-pin (pins segment))
                 (:instance s260-exp-correct-pin-list-has-a-correct-shorter-prefix (pins segment))
                 (:instance s260-exp-a-single-appended-edge-factors-the-running-prefix
                   (prefix (s260-exp-prefix-before-final-pin segment)) (p (car (last segment))) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exp-correct-earlier-retirements-pass-to-a-prefix
                   (prefix (s260-exp-prefix-before-final-pin segment)) (suffix (list (car (last segment)))) (prior (mv-nth 0 (s260-instrumented-rise (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)) (list 1 rx) (s260-source-configuration))))
                   (fixed (s260-source-configuration)) (edge (1+ (1+ (len history)))) (rom (s260-trained-tensors)) (s (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors) (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset))))))
                 (:instance s260-exponential-safety-is-preserved-at-an-appended-first-step-edge
                   (segment (s260-exp-prefix-before-final-pin segment)) (p (car (last segment)))))
           :in-theory (union-theories '(atom endp natp (:type-prescription len) (:e integerp) (:e <) (:e binary-+))
                                     (theory 'minimal-theory))))
  :rule-classes nil)
