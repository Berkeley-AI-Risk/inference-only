(in-package "SV")

(include-book "source-first-step-commit-tape" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

; Identify the two terminal events in the physical and reference records.

(defund s260-last-two-effects (effects)
  (nthcdr (- (len effects) 2) effects))

(defthmd s260-last-two-of-an-appended-pair
  (equal (s260-last-two-effects (append prefix (list first second))) (list first second))
  :hints (("Goal" :induct (len prefix)
           :in-theory (enable s260-last-two-effects nthcdr len))))

(defthmd s260-effect-rows-of-a-tape-store
  (equal (s260-effect-rows :write owner (list (list :tape (list :tape n) tok)))
         (list (list :write owner (list :tape n) tok)))
  :hints (("Goal" :in-theory (union-theories '(s260-effect-rows endp atom (:e eq) (:e equal)
                                               (:e consp) car-cons cdr-cons)
                                             (theory 'minimal-theory)))))

(defthmd s260-last-two-after-read-issue-and-core-write-groups
  (equal (s260-last-two-effects
          (append reads issues writes (list first second)))
         (list first second))
  :hints (("Goal" :use ((:instance s260-last-two-of-an-appended-pair
                        (prefix (append reads issues writes))))
           :in-theory (enable acl2::associativity-of-append))))

(defthmd s260-completion-observer-ends-with-the-winner-read-and-tape-write
  (b* (((mv record next) (s260-observe-source-edge pre post edge ghost))
       (owner (car ghost)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 1)
                  (equal (s260-pin "winner" pre) tok) (unsigned-byte-p 9 tok)
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape n) tok))))
             (and (not next)
                  (equal (s260-last-two-effects (cadr record))
                         (list (list :read owner '(:winner) tok) (list :write owner (list :tape n) tok))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-literal-tape-data)
           :in-theory (union-theories '(s260-observe-source-edge s260-effect-rows-of-a-tape-store
                                      s260-last-two-after-read-issue-and-core-write-groups binary-append mv-nth (:e eql) (:e equal) (:e not)
                                      (:e binary-+) (:e unary--) (:e zp) (:e <) (:e integerp)
                                      endp atom car-cons cdr-cons cons-equal)
                                    (theory 'minimal-theory)))))

(defthmd s260-reference-engine-ends-a-commit-with-the-winner-read-and-tape-write
  (b* (((mv & effects commit) (acl2::tp-engine rom s)) (tok (cadr commit)))
    (implies commit
             (equal (s260-last-two-effects effects)
                    (list (list :read (acl2::tp-get :owner s) '(:winner) tok)
                          (list :write (acl2::tp-get :owner s) (list :tape (len (acl2::tp-get :tape s))) tok)))))
  :hints (("Goal" :in-theory (union-theories '(acl2::tp-engine mv-nth s260-last-two-of-an-appended-pair
                             (:e binary-+) (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-reference-commit-ends-with-the-winner-read-and-tape-write
  (b* (((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom s)) (tok (cadr commit))
       (owner (acl2::tp-get :owner s)) (n (len (acl2::tp-get :tape s))))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) commit)
             (equal (s260-last-two-effects effects)
                    (list (list :read owner '(:winner) tok)
                          (list :write owner (list :tape n) tok)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-ends-a-commit-with-the-winner-read-and-tape-write
                  (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field (:e eq)) (theory 'minimal-theory)))))

; Keep the launch owner across every live-to-live clock.

(defthmd s260-reference-engine-keeps-the-owner-and-empties-the-plan-at-commit
  (b* (((mv next & commit) (acl2::tp-engine rom s)))
    (and (equal (acl2::tp-get :owner next) (acl2::tp-get :owner s))
         (implies commit (not (consp (acl2::tp-get :plan next))))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(acl2::tp-engine acl2::tp-reply s260-reference-get-after-set
                                       mv-nth (:e zp) (:e equal) (:e binary-+) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-running-reference-keeps-the-owner-and-empties-the-plan-at-commit
  (b* (((mv next & commit) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (consp (acl2::tp-get :plan s)) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)))
             (and (equal (acl2::tp-get :owner next) (acl2::tp-get :owner s))
                  (implies (consp (acl2::tp-get :plan next)) (not commit)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-keeps-the-owner-and-empties-the-plan-at-commit
                  (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field (:e eq)) (theory 'minimal-theory)))))

(defthmd s260-on-a-live-to-live-edge-the-observer-and-reference-keep-the-same-owner
  (b* (((mv & pre post) (s260-instrumented-rise prior p fixed))
       ((mv ref & &) (acl2::tp-cycle p edge rom s))
       ((mv & gn) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (s260-running-core-contacts-p p prior fixed edge rom s)
                  (consp (acl2::tp-get :plan s)) (consp (acl2::tp-get :plan ref))
                  (not (s260-reference-cancel-p s))
                  (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior p fixed))) 0)
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (equal (car gn) (acl2::tp-get :owner ref))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-running-reference-keeps-the-owner-and-empties-the-plan-at-commit (rx (cadr p)))
                 (:instance s260-rst-pin-follows-input (pins p))
                 (:instance s260-same-command-contact (pins p) (path "rst_n"))
                 (:instance s260-same-command-contact (pins p) (path "clear"))
                 (:instance s260-running-edge-keeps-observer-owner
                  (pre (mv-nth 1 (s260-instrumented-rise prior p fixed)))
                  (post (mv-nth 2 (s260-instrumented-rise prior p fixed)))
                  (g ghost) (owner (acl2::tp-get :owner s))))
           :in-theory (union-theories '(s260-running-core-contacts-p (:e s260-original-name-p) (:e bitp)
                                       (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defun s260-observer-and-reference-induct (pins prior fixed edge rom s ghost)
  (if (endp pins) (list prior edge s ghost)
    (b* ((p (car pins)) ((mv next pre post) (s260-instrumented-rise prior p fixed))
         ((mv & gn) (s260-observe-source-edge pre post edge ghost))
         ((mv ref & &) (acl2::tp-cycle p edge rom s)))
      (s260-observer-and-reference-induct (cdr pins) next fixed (1+ (nfix edge)) rom ref gn))))

(defthmd s260-running-prefix-keeps-observer-owner-aligned-with-the-live-reference
  (b* ((ref (s260-reference-after-pins pins edge rom s))
       (g (s260-observer-after-pins pins prior fixed edge ghost)))
    (implies (and (s260-running-core-history-p pins prior fixed edge rom s)
                  (s260-reference-run-active-before-each-pin-p pins edge rom s)
                  (s260-released-before-clear-p pins prior fixed)
                  (s260-model-without-cancel pins edge rom s)
                  (consp (acl2::tp-get :plan ref))
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (equal (car g) (acl2::tp-get :owner ref))))
  :hints (("Goal" :induct (s260-observer-and-reference-induct pins prior fixed edge rom s ghost)
           :in-theory (union-theories '(s260-observer-and-reference-induct endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/2" :cases ((consp (cdr pins)))
           :use ((:instance s260-on-a-live-to-live-edge-the-observer-and-reference-keep-the-same-owner (p (car pins)))
                 (:instance s260-reference-run-active-on-the-first-pin (pins (cdr pins))
                    (s (mv-nth 0 (acl2::tp-cycle (car pins) edge rom s))) (edge (1+ (nfix edge)))))
           :expand ((s260-observer-after-pins pins prior fixed edge ghost)
                    (s260-running-core-history-p pins prior fixed edge rom s)
                    (s260-reference-run-active-before-each-pin-p pins edge rom s)
                    (s260-released-before-clear-p pins prior fixed)
                    (s260-model-without-cancel pins edge rom s)
                    (s260-reference-after-pins pins edge rom s)
                    (:free (e state) (s260-reference-after-pins (cdr pins) e rom state)))
           :in-theory (union-theories '(s260-same-service-state endp atom) (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-observer-after-pins pins prior fixed edge ghost)
                                   (s260-reference-after-pins pins edge rom s))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory)))))

; Apply those event and owner facts at the first reference commit.

(defthmd s260-final-winner-and-tape-events-match-on-a-running-commit-edge
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv & effects commit) (acl2::tp-cycle (list 1 rx) edge rom s))
       ((mv record g) (s260-observe-source-edge pre post edge ghost))
       (n (len (acl2::tp-get :tape s))))
    (implies (and (s260-running-core-contacts-p (list 1 rx) prior fixed edge rom s)
                  (consp (acl2::tp-get :plan s)) (not (s260-reference-cancel-p s))
                  (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior (list 1 rx) fixed))) 0)
                  (equal (car ghost) (acl2::tp-get :owner s)) commit
                  (equal (s260-tape-row t pre post) (list (list :tape (list :tape n) (cadr commit)))))
             (and (not g) (equal (s260-last-two-effects (cadr record))
                                 (s260-last-two-effects effects)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (pins (list 1 rx)) (path "rst_n"))
                 (:instance s260-same-command-contact (pins (list 1 rx)) (path "clear"))
                 s260-reference-commit-ends-with-the-winner-read-and-tape-write
                 (:instance s260-completion-observer-ends-with-the-winner-read-and-tape-write
                    (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                    (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed)))
                    (tok (cadr (mv-nth 2 (acl2::tp-cycle (list 1 rx) edge rom s))))
                    (n (len (acl2::tp-get :tape s)))))
           :in-theory (union-theories '(s260-running-core-contacts-p (:e s260-original-name-p) (:e bitp)
                                       (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-permitted-uninterrupted-pin-has-no-clear-or-cancel
  (b* ((p (list 1 rx)))
    (implies (s260-uninterrupted-running-input-p (list p) prior fixed edge rom s)
             (and (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise prior p fixed))) 0)
                  (not (s260-reference-cancel-p s)))))
  :hints (("Goal" :in-theory (union-theories '(s260-uninterrupted-running-input-p s260-released-before-clear-p
                            s260-model-without-cancel endp atom (:e consp) car-cons cdr-cons)
                           (theory 'minimal-theory)))))

(defthmd s260-running-core-contacts-retain-the-first-prefix
  (implies (s260-running-core-history-p (append a b) prior fixed edge rom s)
           (s260-running-core-history-p a prior fixed edge rom s))
  :hints (("Goal" :induct (s260-compute-model-induct a prior fixed edge rom s)
           :in-theory (union-theories '(s260-compute-model-induct s260-running-core-history-p
                              s260-same-service-state len nfix endp atom binary-append
                              car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s260-the-owner-aligns-at-the-end-of-an-uninterrupted-running-prefix
  (implies (and (s260-uninterrupted-running-input-p pins prior fixed edge rom s)
                (s260-running-core-history-p pins prior fixed edge rom s)
                (consp (acl2::tp-get :plan (s260-reference-after-pins pins edge rom s)))
                (equal (car ghost) (acl2::tp-get :owner s)))
           (equal (car (s260-observer-after-pins pins prior fixed edge ghost))
                  (acl2::tp-get :owner (s260-reference-after-pins pins edge rom s))))
  :hints (("Goal" :use (s260-running-prefix-keeps-observer-owner-aligned-with-the-live-reference)
           :in-theory (union-theories '(s260-uninterrupted-running-input-p) (theory 'minimal-theory)))))

(defthmd s260-the-commit-edge-has-matching-context-after-an-uninterrupted-prefix
  (b* ((ending (s260-state-after-pins segment prior fixed))
       (model (s260-reference-after-pins segment edge rom s))
       (at (+ edge (len segment)))
       (whole (append segment (list (list 1 finish-rx)))))
    (implies (and (natp edge) (true-listp segment)
                  (s260-uninterrupted-running-input-p whole prior fixed edge rom s)
                  (s260-running-core-history-p whole prior fixed edge rom s)
                  (equal (car ghost) (acl2::tp-get :owner s)))
             (and (consp (acl2::tp-get :plan model))
                  (s260-running-core-contacts-p (list 1 finish-rx) ending fixed at rom model)
                  (equal (s260-pin "clear" (mv-nth 1 (s260-service-rise ending (list 1 finish-rx) fixed))) 0)
                  (not (s260-reference-cancel-p model))
                  (equal (car (s260-observer-after-pins segment prior fixed edge ghost))
                         (acl2::tp-get :owner model)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-uninterrupted-running-input-splits (a segment) (b (list (list 1 finish-rx))))
                 (:instance s260-uninterrupted-input-leaves-a-live-boundary-before-any-suffix
                   (a segment) (b (list (list 1 finish-rx))))
                 (:instance s260-running-core-contacts-retain-the-first-prefix (a segment) (b (list (list 1 finish-rx))))
                 (:instance s260-read-the-last-running-contacts-after-a-matching-prefix (p (list 1 finish-rx)))
                 (:instance s260-the-owner-aligns-at-the-end-of-an-uninterrupted-running-prefix (pins segment))
                 (:instance s260-a-permitted-uninterrupted-pin-has-no-clear-or-cancel
                   (rx finish-rx) (prior (s260-state-after-pins segment prior fixed))
                   (s (s260-reference-after-pins segment edge rom s)) (edge (+ edge (len segment)))))
           :in-theory (union-theories '((:e consp) car-cons cdr-cons)
                                    (theory 'minimal-theory)))))

(defthmd s260-first-step-commit-effects-follow-the-reference-from-launch
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (ending (s260-state-after-pins segment launched fixed))
       (model (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (p (list 1 finish-rx)) (whole (append segment (list p))) (edge (+ origin (len segment)))
       ((mv & pre post) (s260-instrumented-rise ending p fixed))
       ((mv & effects commit) (acl2::tp-cycle p edge rom model))
       ((mv record g) (s260-observe-source-edge pre post edge ghost)))
    (implies (and (s260-first-run-origin-p history rx powerup launched running origin)
                  (true-listp segment) (bitp finish-rx)
                  (s260-uninterrupted-running-input-p whole launched fixed origin rom running)
                  (equal (car launch-ghost) (acl2::tp-get :owner running))
                  commit)
             (and (not g) (equal (s260-last-two-effects (cadr record))
                                 (s260-last-two-effects effects)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-step-running-uart-contacts-agree-throughout
                   (segment (append segment (list (list 1 finish-rx)))))
                 (:instance s260-the-commit-edge-has-matching-context-after-an-uninterrupted-prefix
                   (prior launched) (edge origin) (fixed (s260-source-configuration))
                   (rom (s260-trained-tensors)) (s running) (ghost launch-ghost))
                 (:instance s260-the-uninterrupted-first-step-commit-matches-the-tape-and-its-observed-write (probe 0))
                 (:instance s260-final-winner-and-tape-events-match-on-a-running-commit-edge
                   (rx finish-rx) (prior (s260-state-after-pins segment launched (s260-source-configuration)))
                   (ghost (s260-observer-after-pins segment launched (s260-source-configuration) origin launch-ghost))
                   (s (s260-reference-after-pins segment origin (s260-trained-tensors) running))
                   (edge (+ origin (len segment))) (rom (s260-trained-tensors)) (fixed (s260-source-configuration))))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e consp) car-cons cdr-cons)
                                    (theory 'minimal-theory)))))

; Read the physical record from the trace that begins at the compulsory reset.

(defthmd s260-first-step-launch-establishes-the-owner-of-the-reference-plan
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (edge (1+ (len history)))
       ((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv ref & &) (acl2::tp-cycle (list 1 rx) edge rom before)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx))
             (and (equal (mv-nth 1 (s260-observe-source-edge pre post edge ghost)) (list edge nil))
                  (equal (acl2::tp-get :owner ref) edge))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-first-launch-context-from-reset (rom (s260-trained-tensors)))
                 (:instance s260-physical-owner-at-first-launch
                   (prior (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration)))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history))) (fixed (s260-source-configuration))
                   (g (s260-serializer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) nil)))
                 (:instance s260-reference-at-launch-is-quiet (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))
                   (edge (1+ (len history)))))
           :in-theory (union-theories '(s260-command-invariant) (theory 'minimal-theory)))))

(defthmd s260-read-at-the-end-of-an-appended-prefix
  (equal (nth (+ (len a) (nfix n)) (append a b)) (nth n b))
  :hints (("Goal" :induct (len a) :in-theory (enable len nth))))

(defthmd s260-single-observed-clock-record
  (b* (((mv & pre post) (s260-instrumented-rise prior p fixed)))
    (equal (nth 0 (s260-observed-trace (list p) prior fixed edge ghost))
           (mv-nth 0 (s260-observe-source-edge pre post edge ghost))))
  :hints (("Goal" :expand ((s260-observed-trace (list p) prior fixed edge ghost))
           :in-theory (union-theories '(s260-run-nth-cons (:e zp) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-read-the-single-record-after-an-observed-prefix
  (b* ((next (s260-state-after-pins segment prior fixed))
       (g (s260-observer-after-pins segment prior fixed edge ghost))
       ((mv & pre post) (s260-instrumented-rise next p fixed)))
    (implies (natp edge)
             (equal (nth (len segment) (s260-observed-trace (append segment (list p)) prior fixed edge ghost))
                    (mv-nth 0 (s260-observe-source-edge pre post (+ edge (len segment)) g)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-physical-trace-append (a segment) (b (list p)))
                 (:instance s260-observed-trace-length (pins segment))
                 (:instance s260-read-at-the-end-of-an-appended-prefix
                   (a (s260-observed-trace segment prior fixed edge ghost))
                   (b (s260-observed-trace (list p) (s260-state-after-pins segment prior fixed)
                         fixed (+ edge (len segment)) (s260-observer-after-pins segment prior fixed edge ghost)))
                   (n 0))
                 (:instance s260-single-observed-clock-record
                   (prior (s260-state-after-pins segment prior fixed)) (edge (+ edge (len segment)))
                   (ghost (s260-observer-after-pins segment prior fixed edge ghost))))
           :in-theory (union-theories '(acl2::unicity-of-0 acl2::commutativity-of-+ fix (:e nfix) (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthmd s260-after-reset-prefix-and-launch-records
  (implies (equal (len rows) (len history))
           (equal (nth (+ (1+ (1+ (len history))) (len segment))
                       (cons reset (append rows (cons launch suffix))))
                  (nth (len segment) suffix)))
  :hints (("Goal" :in-theory (enable acl2::nth-of-append s260-run-nth-cons))))

(defthmd s260-observed-commit-record-uses-the-owner-established-by-the-launch
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       (p (list 1 finish-rx)) (segment-and-end (append segment (list p)))
       (seq (append history (cons (list 1 rx) segment-and-end)))
       (records (s260-observed-from-reset seq powerup)))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx))
             (equal (nth (+ origin (len segment)) records)
                    (nth (len segment) (s260-observed-trace segment-and-end launched fixed origin (list owner nil))))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-physical-trace-append
                   (a history) (b (cons (list 1 rx) (append segment (list (list 1 finish-rx)))))
                   (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (ghost nil))
                 (:instance s260-observed-trace-length
                   (pins history) (prior (s260-post-reset-state powerup)) (fixed (s260-source-configuration)) (edge 1) (ghost nil))
                 (:instance s260-first-step-launch-establishes-the-owner-of-the-reference-plan
                   (ghost (s260-observer-after-pins history (s260-post-reset-state powerup) (s260-source-configuration) 1 nil))))
           :expand ((:free (ending at ghost) (s260-observed-trace (cons (list 1 rx) (append segment (list (list 1 finish-rx))))
                                                               ending (s260-source-configuration) at ghost)))
           :in-theory (union-theories '(s260-trace-after-compulsory-reset s260-after-reset-prefix-and-launch-records nfix s260-observed-trace-length
                                       natp (:type-prescription len) (:e integerp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-the-first-step-commit-ends-with-the-reference-winner-read-and-tape-write
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (before (s260-reference-after-pins history 1 rom (acl2::tp-reset)))
       (prior (s260-state-after-pins history (s260-post-reset-state powerup) fixed))
       (owner (1+ (len history))) (origin (1+ owner)) (edge (+ origin (len segment)))
       ((mv launched & &) (s260-instrumented-rise prior (list 1 rx) fixed))
       ((mv running & &) (acl2::tp-cycle (list 1 rx) owner rom before))
       (model (s260-reference-after-pins segment origin rom running))
       (p (list 1 finish-rx)) (pins (append segment (list p)))
       ((mv & effects commit) (acl2::tp-cycle p edge rom model))
       (seq (append history (cons (list 1 rx) pins)))
       (record (nth edge (s260-observed-from-reset seq powerup))))
    (implies (and (acl2::tp-pins-p history) (s260-before-accepted-step-p history 1 rom (acl2::tp-reset))
                  (equal (nth 1 (s260-nonrunning-actions before)) 1) (bitp rx)
                  (true-listp segment) (bitp finish-rx)
                  (acl2::tp-pins-p pins) (s260-released-before-clear-p pins launched fixed)
                  (s260-model-without-cancel pins origin rom running)
                  (s260-reference-run-active-before-each-pin-p pins origin rom running)
                  commit)
             (equal (s260-last-two-effects (cadr record)) (s260-last-two-effects effects))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-first-step-launch-establishes-the-owner-of-the-reference-plan
                 s260-observed-commit-record-uses-the-owner-established-by-the-launch
                 (:instance s260-read-the-single-record-after-an-observed-prefix
                   (p (list 1 finish-rx)) (fixed (s260-source-configuration))
                   (prior (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (edge (1+ (1+ (len history)))) (ghost (list (1+ (len history)) nil)))
                 (:instance s260-first-step-commit-effects-follow-the-reference-from-launch
                   (launched (mv-nth 0 (s260-instrumented-rise
                                     (s260-state-after-pins history (s260-post-reset-state powerup) (s260-source-configuration))
                                     (list 1 rx) (s260-source-configuration))))
                   (running (mv-nth 0 (acl2::tp-cycle (list 1 rx) (1+ (len history)) (s260-trained-tensors)
                                    (s260-reference-after-pins history 1 (s260-trained-tensors) (acl2::tp-reset)))))
                   (origin (1+ (1+ (len history)))) (launch-ghost (list (1+ (len history)) nil))))
           :in-theory (union-theories '(s260-first-run-origin-p s260-uninterrupted-running-input-p
                                       natp (:type-prescription len) (:e integerp) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
