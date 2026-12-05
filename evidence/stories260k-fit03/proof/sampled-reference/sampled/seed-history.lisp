(in-package "ACL2")
(include-book "service" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; The pair is the last accepted public seed and the current two random words.
; Check values carried in the effect records against this independent replay.
(defun ts-replay-seed-effects (effects seed rng)
  (if (endp effects) (mv seed rng t)
    (let* ((event (car effects)) (tail (cdr effects)) (tag (car event)))
      (case tag
        (:reset (ts-replay-seed-effects tail 0 (ts-initial 0)))
        (:set-seed
         (let* ((next (caddr event)) (initial (ts-initial next)))
           (if (equal initial (cadddr event))
               (ts-replay-seed-effects tail next initial)
             (mv seed rng nil))))
        (:rewind
         (let ((initial (ts-initial seed)))
           (if (equal initial (caddr event))
               (ts-replay-seed-effects tail seed initial)
             (mv seed rng nil))))
        (:sample-commit
         (let ((next (ts-advance rng)))
           (if (and (equal rng (caddr event)) (equal next (nth 4 event)))
               (ts-replay-seed-effects tail seed next)
             (mv seed rng nil))))
        (otherwise (ts-replay-seed-effects tail seed rng))))))

(defun ts-reference-seed-effects-match (next effects prior)
  (mv-let (seed rng ok)
    (ts-replay-seed-effects effects (tp-get :seed prior) (tp-get :rng prior))
    (and ok (equal seed (tp-get :seed next)) (equal rng (tp-get :rng next)))))

(local (defthm ts-seed-get-set
  (equal (tp-get key (tp-set updated value s))
         (if (equal key updated) value (tp-get key s)))
  :hints (("Goal" :induct (put-assoc-equal updated value s)
           :in-theory (enable tp-get tp-set)))))

(local (defthm ts-seed-reads-do-not-change-generator
  (equal (mv-list 3 (ts-replay-seed-effects (tp-reads args owner) seed rng))
         (list seed rng t))))

(local (defthm ts-core-clock-keeps-the-same-seed
  (mv-let (next effects commit) (ts-core-clock rom s)
    (declare (ignore commit))
    (ts-reference-seed-effects-match next effects s))
  :hints (("Goal" :in-theory (e/d (ts-core-clock ts-score ts-write-row ts-update
                                 ts-reference-seed-effects-match)
                                (tp-get tp-set tp-read tp-write tp-decode tp-count
                                 tp-transaction tp-reads))))))

(local (defthm ts-sample-clock-follows-seed-replay
  (mv-let (next effects commit) (ts-sample-clock rom s)
    (declare (ignore commit))
    (ts-reference-seed-effects-match next effects s))
  :hints (("Goal" :in-theory (union-theories
            '(ts-sample-clock ts-reference-seed-effects-match ts-update tp-reply ts-write-row
              ts-seed-get-set ts-replay-seed-effects car-cons cdr-cons binary-append nth
              (:e car) (:e cdr) (:e equal) (:e endp) (:e zp) (:e nth) (:e nfix) (:e member-equal)
              (:e binary-+) mv-nth (:e mv-nth))
            (theory 'minimal-theory))))))

(local (defthm ts-base-command-keeps-sampler-state
  (mv-let (next effects commit) (tp-dispatch rom frame edge s)
    (declare (ignore commit))
    (implies (and (not (tp-get :plan s))
                  (not (and (eql (tp-kind frame) 2) (equal (tp-token frame) 0))))
             (ts-reference-seed-effects-match next effects s)))
  :hints (("Goal" :in-theory (e/d (tp-dispatch ts-reference-seed-effects-match tp-reply)
                                (tp-get tp-set tp-frame tp-kind tp-token tp-plan tp-engine))))))

(local (defthm ts-seed-dispatch-follows-replay
  (mv-let (next effects commit) (ts-dispatch rom packet edge s)
    (declare (ignore commit))
    (ts-reference-seed-effects-match next effects s))
  :hints (("Goal" :use (ts-core-clock-keeps-the-same-seed ts-sample-clock-follows-seed-replay
                         (:instance ts-base-command-keeps-sampler-state (frame packet)))
           :in-theory (e/d (ts-dispatch ts-reference-seed-effects-match ts-update tp-reply)
                                (tp-get tp-set tp-frame tp-kind tp-token ts-initial ts-seed-bytes
                                 ts-core-clock ts-sample-clock tp-dispatch ts-core-plan))))))

(defthm ts-seed-cycle-follows-replay
  (mv-let (next effects commit) (ts-cycle pins edge rom s)
    (declare (ignore commit))
    (ts-reference-seed-effects-match next effects s))
  :hints (("Goal"
           :use ((:instance ts-seed-dispatch-follows-replay
                   (packet (mv-nth 0 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s))))
                   (s (tp-set :wait (mv-nth 2 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s)))
                       (tp-set :partial (mv-nth 1 (ts-parse (nth 6 (tp-get :rx s)) (tp-get :partial s) (tp-get :wait s)))
                        (tp-set :rx (tp-rx (cadr pins) (tp-get :rx s)) s))))))
           :in-theory (e/d (ts-cycle ts-reference-seed-effects-match ts-reset ts-update)
                                (tp-get tp-set ts-dispatch tp-rx tp-tx-advance ts-parse ts-initial)))))

(defun ts-seed-history-follows-replay-p (history edge rom s seed rng)
  (if (endp history) (and (equal seed (tp-get :seed s)) (equal rng (tp-get :rng s)))
    (mv-let (next effects commit) (ts-cycle (car history) edge rom s)
      (declare (ignore commit))
      (mv-let (next-seed next-rng valid) (ts-replay-seed-effects effects seed rng)
        (and valid
             (ts-seed-history-follows-replay-p (cdr history) (1+ edge) rom next next-seed next-rng))))))

(defthm ts-reference-seed-provenance-for-every-finite-history
  (implies (and (equal (tp-get :seed s) seed) (equal (tp-get :rng s) rng))
           (ts-seed-history-follows-replay-p history edge rom s seed rng))
  :hints (("Goal" :induct (ts-seed-history-follows-replay-p history edge rom s seed rng)
           :in-theory (e/d (ts-reference-seed-effects-match)
                           (tp-get ts-cycle ts-replay-seed-effects)))
          ("Subgoal *1/2" :use ((:instance ts-seed-cycle-follows-replay
                                          (pins (car history)))))
          ("Subgoal *1/3" :use ((:instance ts-seed-cycle-follows-replay
                                          (pins (car history)))))))
