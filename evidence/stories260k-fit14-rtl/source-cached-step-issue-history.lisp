(in-package "SV")

(include-book "source-cached-step-issue-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))

; Recover both fetch clocks from any reached issue edge.

(defthmd s260-reference-engine-reaches-age-two-only-from-age-one
  (implies (and (natp (acl2::tp-get :age s))
                (equal (acl2::tp-get :age (mv-nth 0 (acl2::tp-engine rom s))) 2))
           (equal (acl2::tp-get :age s) 1))
  :hints (("Goal" :in-theory
           (e/d (acl2::tp-engine acl2::tp-reply s260-reference-get-after-set)
                (acl2::tp-get acl2::tp-decode acl2::tp-transaction acl2::tp-slot
                 acl2::tp-set acl2::tp-read acl2::tp-write))
           :do-not-induct t)))

(defthmd s260-running-reference-reaches-age-two-only-from-age-one
  (b* (((mv next & &) (acl2::tp-cycle (list 1 rx) edge rom s)))
    (implies (and (acl2::m5d-engine-valid rom s) (not (acl2::tp-get :tx s))
                  (not (s260-reference-cancel-p s)) (natp (acl2::tp-get :age s))
                  (equal (acl2::tp-get :age next) 2))
             (equal (acl2::tp-get :age s) 1)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-validated-engine-has-a-plan
                 s260-reference-executes-the-engine-on-any-running-noncancel-clock
                 (:instance s260-reference-engine-reaches-age-two-only-from-age-one
                   (s (s260-receiving-reference s rx))))
           :in-theory (union-theories '(s260-receiving-keeps-engine-field eq (:e equal))
                                      (theory 'minimal-theory)))))

(defthmd s260-the-second-fetch-precedes-the-matched-age-two-transaction
  (b* ((p (list 1 rx))
       ((mv next sample &) (s260-service-rise prior p fixed))
       ((mv model & &) (acl2::tp-cycle p edge rom s))
       (q (s260-saved-cursor prior fixed)))
    (implies (and (bitp rx) (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p sample) (not (s260-reference-cancel-p s))
                  (equal (acl2::tp-get :age model) 2))
             (and (equal (acl2::tp-get :age s) 1)
                  (equal (nth 2 (s260-saved-cursor next fixed)) (nth 2 q))
                  (equal (nth 4 (s260-saved-cursor next fixed)) (nth 4 q))
                  (equal (acl2::m5d-inflight rom model) (acl2::m5d-inflight rom s))
                  (s260-core-matches-running-model next fixed model rom))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-running-reference-reaches-age-two-only-from-age-one
                 s260-synchronized-intake-clock
                 (:instance s260-running-register-limits-for-bank-strobes (q (s260-saved-cursor prior fixed)))
                 stories260k-rtl-all-104-source-sites-select-the-current-model-transaction-and-drive-its-opcode)
           :in-theory (union-theories '(s260-core-matches-running-model
                                        unsigned-byte-p integer-range-p natp (:e expt) (:e equal) (:e <))
                                      (theory 'minimal-theory)))))

(defthmd s260-a-cached-age-two-clock-has-the-same-transaction-as-its-wait-clock
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (prefix (s260-exp-prefix-before-final-pin segment))
       (wait-rx (cadr (car (last segment))))
       (wait-state (s260-state-after-pins prefix launched fixed))
       (m (s260-reference-after-pins prefix origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (and (equal (acl2::tp-get :age m) 1)
                  (equal (acl2::m5d-inflight rom m) (acl2::m5d-inflight rom s))
                  (equal (nth 2 (s260-saved-cursor wait-state fixed))
                         (nth 2 (s260-saved-cursor before fixed)))
                  (equal (nth 4 (s260-saved-cursor wait-state fixed))
                         (nth 4 (s260-saved-cursor before fixed)))
                  (true-listp prefix) (bitp wait-rx)
                  (equal (append prefix (list (list 1 wait-rx))) segment)
                  (s260-reference-running-input-p segment origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-cached-positive-age-context-includes-its-previous-pin
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (s260-exp-prefix-before-final-pin segment))
                   (finish-rx (cadr (car (last segment)))))
                 (:instance s260-the-second-fetch-precedes-the-matched-age-two-transaction
                   (prior (s260-state-after-pins (s260-exp-prefix-before-final-pin segment)
                            launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins (s260-exp-prefix-before-final-pin segment)
                        origin (s260-trained-tensors) running))
                   (edge (+ origin (len (s260-exp-prefix-before-final-pin segment))))
                   (rx (cadr (car (last segment))))))
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory)))))

(defthmd s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (prefix (s260-exp-prefix-before-final-pin segment))
       (fetch-prefix (s260-exp-prefix-before-final-pin prefix))
       (fetch-rx (cadr (car (last prefix))))
       (wait-rx (cadr (car (last segment))))
       (fetch-state (s260-state-after-pins fetch-prefix launched fixed))
       (f (s260-reference-after-pins fetch-prefix origin rom running)))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (and (equal (acl2::tp-get :age f) 0)
                  (equal (acl2::m5d-inflight rom f) (acl2::m5d-inflight rom s))
                  (equal (nth 2 (s260-saved-cursor fetch-state fixed))
                         (nth 2 (s260-saved-cursor before fixed)))
                  (true-listp fetch-prefix) (bitp fetch-rx) (bitp wait-rx)
                  (equal (append (append fetch-prefix (list (list 1 fetch-rx)))
                                 (list (list 1 wait-rx)))
                         segment)
                  (s260-reference-running-input-p segment origin rom running))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-a-cached-age-two-clock-has-the-same-transaction-as-its-wait-clock
                 (:instance s260-cached-positive-age-context-includes-its-previous-pin
                   (segment (s260-exp-prefix-before-final-pin segment))
                   (finish-rx (cadr (car (last segment)))))
                 (:instance s260-a-cached-finishing-edge-and-its-prefix-are-matched
                   (segment (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (finish-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment))))))
                 (:instance s260-the-fetch-precedes-the-matched-age-one-transaction
                   (prior (s260-state-after-pins
                            (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment))
                            launched (s260-source-configuration)))
                   (fixed (s260-source-configuration)) (rom (s260-trained-tensors))
                   (s (s260-reference-after-pins
                        (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment))
                        origin (s260-trained-tensors) running))
                   (edge (+ origin (len (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))))
                   (rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))))
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory)))))

; Retain their physical read addresses in the observer's accumulated state.

(defthmd s260-observer-after-pins-joins-prefix-and-suffix
  (implies (natp edge)
           (equal (s260-observer-after-pins (append a b) prior fixed edge ghost)
                  (s260-observer-after-pins b (s260-state-after-pins a prior fixed) fixed
                                           (+ edge (len a))
                                           (s260-observer-after-pins a prior fixed edge ghost))))
  :hints (("Goal" :induct (s260-observer-after-pins a prior fixed edge ghost)
           :in-theory (union-theories '(s260-observer-after-pins s260-state-after-pins
                                        s260-advance-prefix-edge binary-append
                                        len nfix natp endp atom car-cons cdr-cons
                                        acl2::commutativity-of-+ associativity-of-+ unicity-of-0 fix
                                        (:type-prescription len)
                                        (:e consp) (:e binary-+) (:e nfix) (:e len))
                                      (theory 'minimal-theory)))))

(defthmd s260-observer-after-the-appended-pin-is-the-next-ghost
  (b* ((at (s260-state-after-pins a prior fixed))
       ((mv & pre post) (s260-instrumented-rise at p fixed))
       (past (s260-observer-after-pins a prior fixed edge ghost)))
    (implies (natp edge)
             (equal (s260-observer-after-pins (append a (list p)) prior fixed edge ghost)
                    (mv-nth 1 (s260-observe-source-edge pre post (+ edge (len a)) past)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-observer-after-pins-joins-prefix-and-suffix (b (list p))))
           :expand ((:free (state edge0 g)
                      (s260-observer-after-pins (list p) state fixed edge0 g))
                    (:free (state edge0 g)
                      (s260-observer-after-pins nil state fixed edge0 g)))
           :in-theory (union-theories '(endp atom car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory)))))

(defthmd s260-cached-age-two-observer-history-keeps-the-two-actual-fetches
  (b* ((rom (s260-trained-tensors)) (fixed (s260-source-configuration))
       (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin fixed)))
       (p (list 1 finish-rx))
       (before (s260-state-after-pins segment launched fixed))
       (s (s260-reference-after-pins segment origin rom running))
       (ghost (s260-observer-after-pins segment launched fixed origin launch-ghost))
       (pc (nth 2 (s260-saved-cursor before fixed))))
    (implies (and (s260-cached-step-origin-p history launched running origin)
                  (s260-cached-uart-entry-p launched running)
                  (true-listp segment) (bitp finish-rx)
                  (s260-reference-running-input-p (append segment (list p)) origin rom running)
                  (equal (acl2::tp-get :age s) 2))
             (equal (cadr ghost) (s260-reference-slot-saved-reads pc (acl2::m5d-inflight rom s)))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-a-cached-origin-has-a-ready-controller-and-a-natural-clock
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-age-two-clock-follows-the-two-live-fetch-pins
                   (launched (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))))
                 (:instance s260-a-cached-issue-after-two-fetches-has-the-exact-saved-read-rows
                   (prefix (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment)))
                   (fetch-rx (cadr (car (last (s260-exp-prefix-before-final-pin segment)))))
                   (wait-rx (cadr (car (last segment))))
                   (ghost (s260-observer-after-pins
                            (s260-exp-prefix-before-final-pin (s260-exp-prefix-before-final-pin segment))
                            (mv-nth 0 (s260-instrumented-rise prior launch-pin (s260-source-configuration)))
                            (s260-source-configuration) origin launch-ghost))))
           :in-theory (union-theories '(s260-observer-after-the-appended-pin-is-the-next-ghost
                                        s260-exp-state-after-the-appended-pin
                                        (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
