(in-package "SV")

(include-book "source-idle-invariant" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-v2-reset-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s260-released-idle-gates
  (implies (equal (s260-port-values (s260-reset-observer-paths) pre) (s260-idle-low-words))
    (and (equal (s260-pin "rst_n" pre) 1) (s260-quiet-before-p pre)))
  :hints (("Goal" :use (s260-observer-reset-path-head
               (:instance s260-zero-words-imply-quiet (paths (cdr (s260-reset-observer-paths))) (sample pre)))
           :expand ((s260-port-values (s260-reset-observer-paths) pre))
           :in-theory (union-theories '(s260-idle-low-words s260-quiet-before-p s260-pin cons-equal endp atom)
                                      (theory 'minimal-theory)))))
(defthmd s260-released-idle-post
  (implies (equal (s260-port-values (s260-idle-post-keys) post) '(1 0 0 0))
    (and (equal (s260-pin "uart_tx" post) 1)
         (equal (s260-pin '("core" "root" . "busy_q") post) 0)
         (equal (s260-pin '("core" "divider" . "busy_q") post) 0)))
  :hints (("Goal" :in-theory (enable s260-pin s260-idle-post-keys s260-port-values))))
(defthmd s260-released-idle-record
  (implies (and (s260-quiet-before-p pre) (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "uart_tx" post) 1)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0))
    (equal (mv-nth 0 (s260-observe-source-edge pre post edge ghost)) '(((:uart-tx . 1)) nil)))
  :hints (("Goal" :in-theory (union-theories '(s260-observe-source-edge s260-reset-has-no-memory-effects
                 s260-tape-quiet-on-reset s260-reset-has-no-arithmetic-issue s260-reorder-empty (:e s260-effect-rows)
                 (:e s260-issue-events) s260-effect-rows s260-issue-events (:e len) (:e unary--) (:e s260-pin-word) (:e booleanp)
                 mv-nth (:e zp)) (theory 's260-observer-low-theory)))))
(defthmd s260-idle-record-on-source
  (implies (s260-binding-agrees-p (s260-idle-invariant-bits) prior)
    (let ((sample (s260-instrumented-rise prior '(1 1) fixed)))
      (equal (mv-nth 0 (s260-observe-source-edge (mv-nth 1 sample) (mv-nth 2 sample) edge ghost)) '(((:uart-tx . 1)) nil))))
  :hints (("Goal" :use (s260-quiescent-rising-edge-samples
              (:instance s260-released-idle-gates (pre (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed))))
              (:instance s260-released-idle-post (post (mv-nth 2 (s260-instrumented-rise prior '(1 1) fixed))))
              (:instance s260-released-idle-record (pre (mv-nth 1 (s260-instrumented-rise prior '(1 1) fixed)))
                         (post (mv-nth 2 (s260-instrumented-rise prior '(1 1) fixed))))) :in-theory (theory 'minimal-theory))))

(defund s260-idle-reference () (acl2::tp-set :partial nil (acl2::tp-reset)))
(defund s260-idle-reference-p (s)
  (or (equal s (acl2::tp-reset)) (equal s (s260-idle-reference))))
(defthmd s260-inactive-reference-clock
  (implies (s260-idle-reference-p s)
           (equal (acl2::tp-cycle '(1 1) edge rom s) (list (s260-idle-reference) nil nil)))
  :hints (("Goal" :cases ((equal s (acl2::tp-reset)))
           :in-theory (union-theories '(s260-idle-reference-p (:e acl2::tp-reset) (:e s260-idle-reference)
             acl2::tp-cycle acl2::tp-dispatch (:e acl2::tp-rx) (:e acl2::tp-packet) (:e acl2::tp-kind) (:e acl2::tp-token)
             (:e acl2::tp-get) (:e acl2::tp-set) mv-nth (:e zp) (:e car) (:e cdr) (:e nth) (:e eql) (:e eq) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))
(defthmd s260-v2-idle-cons
  (implies (s260-idle-reference-p s)
    (equal (acl2::tp-v2-matches (cons '(1 1) pins) (cons '(((:uart-tx . 1)) nil) records) edge rom s)
           (acl2::tp-v2-matches pins records (1+ edge) rom (s260-idle-reference))))
  :hints (("Goal" :expand ((acl2::tp-v2-matches (cons '(1 1) pins) (cons '(((:uart-tx . 1)) nil) records) edge rom s))
           :in-theory (union-theories '(s260-inactive-reference-clock (:e acl2::tp-tx-pin) (:e acl2::tp-get) (:e s260-idle-reference)
               (:e acl2::tp-v2-effects-okp) mv-nth (:e zp) endp atom (:e true-listp) (:e len) car-cons cdr-cons (:e car) (:e cdr) (:e consp))
                                      (theory 'minimal-theory)))))

(defund s260-idle-pin-p (p)
  (or (equal p '(1 1)) (and (equal p (list 0 (cadr p))) (bitp (cadr p)))))
(defun s260-idle-input-history-p (pins)
  (if (atom pins) (null pins)
    (and (s260-idle-pin-p (car pins)) (s260-idle-input-history-p (cdr pins)))))
(defund s260-next-idle-reference (p)
  (if (equal p '(1 1)) (s260-idle-reference) (acl2::tp-reset)))
(defthmd s260-idle-reference-next-is-valid
  (s260-idle-reference-p (s260-next-idle-reference p))
  :hints (("Goal" :in-theory (enable s260-idle-reference-p s260-next-idle-reference))))
(defthmd s260-v2-idle-at-either-input
  (implies (and (s260-idle-pin-p p) (s260-idle-reference-p s)
                (s260-binding-agrees-p (s260-idle-invariant-bits) prior))
    (b* (((mv next pre post) (s260-instrumented-rise prior p fixed))
         ((mv record &) (s260-observe-source-edge pre post edge ghost)))
      (and (s260-binding-agrees-p (s260-idle-invariant-bits) next)
           (equal (acl2::tp-v2-matches (cons p pins) (cons record records) edge rom s)
                  (acl2::tp-v2-matches pins records (1+ edge) rom (s260-next-idle-reference p))))))
  :hints (("Goal" :cases ((equal p '(1 1)))
           :use (s260-idle-invariant-closed s260-idle-record-on-source s260-v2-idle-cons
               (:instance s260-reset-record-at-pair)
               (:instance s260-v2-reset-at-pair (state0 s))
               (:instance s260-idle-invariant-after-reset (rx (cadr p))))
           :in-theory (union-theories '(s260-idle-pin-p s260-next-idle-reference
              bitp (:e 4vec-p) mv-nth (:e zp) car-cons cdr-cons) (theory 'minimal-theory)))))
(defun s260-history-idle-induct (pins prior fixed edge ghost s)
  (if (endp pins) (list prior fixed edge ghost s)
    (b* (((mv next pre post) (s260-instrumented-rise prior (car pins) fixed))
         ((mv & next-ghost) (s260-observe-source-edge pre post edge ghost)))
      (s260-history-idle-induct (cdr pins) next fixed (1+ (nfix edge)) next-ghost (s260-next-idle-reference (car pins))))))
(defthmd s260-v2-idle-from-aligned-state
  (implies (and (s260-idle-input-history-p pins) (natp edge) (s260-idle-reference-p s)
                (s260-binding-agrees-p (s260-idle-invariant-bits) prior))
    (acl2::tp-v2-matches pins (s260-observed-trace pins prior fixed edge ghost) edge rom s))
  :hints (("Goal" :induct (s260-history-idle-induct pins prior fixed edge ghost s)
           :in-theory (union-theories '(s260-history-idle-induct s260-idle-input-history-p
                s260-idle-reference-next-is-valid endp atom car-cons cdr-cons) (theory 'minimal-theory)))
          ("Subgoal *1/2" :use ((:instance s260-v2-idle-at-either-input (p (car pins)) (pins (cdr pins))
                        (records (s260-observed-trace (cdr pins) (mv-nth 0 (s260-instrumented-rise prior (car pins) fixed))
                                     fixed (1+ (nfix edge))
                                     (mv-nth 1 (s260-observe-source-edge (mv-nth 1 (s260-instrumented-rise prior (car pins) fixed))
                                             (mv-nth 2 (s260-instrumented-rise prior (car pins) fixed)) edge ghost))))))
           :expand ((s260-idle-input-history-p pins) (s260-observed-trace pins prior fixed edge ghost))
           :in-theory (union-theories '(s260-idle-reference-next-is-valid endp atom car-cons cdr-cons nfix natp acl2::car-cdr-elim)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :expand ((s260-idle-input-history-p pins) (:free (rs) (acl2::tp-v2-matches pins rs edge rom s)))
           :in-theory (union-theories '(s260-observed-trace s260-v2-empty endp atom car-cons cdr-cons) (theory 'minimal-theory)))))
(defthm stories260k-rtl-every-post-reset-idle-line-history-satisfies-the-published-v2-relation
  (implies (s260-idle-input-history-p history)
    (let ((records (s260-observed-from-reset history powerup)))
      (and (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (acl2::tp-v2-matches history (cdr records) 1 rom (acl2::tp-reset)))))
  :hints (("Goal" :use (stories260k-rtl-first-record-from-the-configured-source-is-the-compulsory-v2-reset
               (:instance s260-idle-invariant-after-reset
                     (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1) (fixed (s260-source-configuration)))
               (:instance s260-v2-idle-from-aligned-state (pins history) (edge 1) (s (acl2::tp-reset)) (fixed (s260-source-configuration))
                   (ghost nil) (prior (mv-nth 0 (s260-instrumented-rise
                         (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup) '(0 1) (s260-source-configuration)))))
               (:instance stories260k-rtl-every-reset-edge-produces-exactly-the-v2-reset-record-and-clears-the-owner
                    (prior (svex-env-extract (svex-alist-keys (car (s260-machine))) powerup)) (rx 1) (edge 0) (ghost nil) (fixed (s260-source-configuration))))
           :expand ((:free (prior fixed) (s260-observed-trace (cons '(0 1) history) prior fixed 0 nil)))
           :in-theory (union-theories '(s260-observed-from-reset (:e s260-idle-reference-p) (:e acl2::tp-reset) (:e 4vec-p)
                    mv-nth (:e zp) car-cons cdr-cons endp atom (:e consp) (:e natp) (:e nfix) (:e binary-+)) (theory 'minimal-theory))))
  :rule-classes nil)
