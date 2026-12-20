(in-package "SV")

; Separate evaluations of the compiled SVTV cones with selected register
; and wire values. These do not claim a from-reset six-layer witness.
(acl2::set-slow-alist-action nil)
(defconst *fq672-shell-test-contacts*
  '((reset-low-c . -1) (reset-low . 1) (reset-rise-c . -1) (reset-rise . 1)
    (reset-after-c . -1) (reset-after . 1) (clear-rise-c . -1) (clear-rise . 0)
    (locked-c . -1) (locked . 1) (upstream-c . -1) (upstream . 0)
    (child-c . -1) (child . 0) (lock-fault-c . -1) (lock-fault . 0)
    (watchdog-c . -1) (watchdog . 0) (private-fault-c . -1) (private-fault . 0)
    (fail-c . -1) (fail . 0) (phase-c . -1) (tape-c . -1) (committed-c . -1)
    (position-c . -1) (prefixes-c . -1) (hidden-c . -1)))

(defun fq672-check-admission (committed tape hidden)
  (let* ((env (append *fq672-shell-test-contacts*
                      '((phase . 0) (clear-low-c . -1) (clear-low . 0)
                        (step-c . -1) (step . 1) (append-c . -1) (append . 0)
                        (token-c . -1) (token . 378) (owner-c . -1) (owner . 0)
                        (position . 0))
                      (list (cons 'prefixes (* committed #x001001001001001001))
                            (cons 'committed committed) (cons 'tape tape) (cons 'hidden hidden))))
         (out (svtv-run (fq468-shell-prefix-admission-ports) env
                        :include '(step-take next-position next-tape next-phase) :boolvars nil)))
    (list (svex-env-lookup 'step-take out) (svex-env-lookup 'next-position out)
          (svex-env-lookup 'next-tape out) (svex-env-lookup 'next-phase out))))

; Supply six actual 12-bit fields, then feed the RTL comparison result
; to the commit cone. The mismatch case corrupts just the low field.
(defun fq672-check-prefixes (position matching)
  (let* ((words (* (+ 1 position) #x001001001001001001))
         (env (list '(prefixes-c . -1) '(position-c . -1) (cons 'position position)
                    (cons 'prefixes (if (equal matching 1) words (logxor words 1))))))
    (svex-env-lookup 'next-matches (svtv-run (fq468-terminal-prefix-ports) env
                                             :include '(next-matches) :boolvars nil))))

(defun fq672-check-commit (position tape busy matching)
  (let* ((env (append *fq672-shell-test-contacts*
                      '((phase . 10) (clear-c . -1) (clear . 0)
                        (public-fault-c . -1) (public-fault . 0) (hidden . 0)
                        (done-c . -1) (done . 0) (busy-c . -1))
                      (list (cons 'busy busy) (cons 'prefixes (fq672-check-prefixes position matching))
                            (cons 'position position) (cons 'committed position) (cons 'tape tape))))
         (out (svtv-run (fq468-terminal-layer-five-shell-ports) env
                        :include '(next-position next-committed next-phase next-fail) :boolvars nil)))
    (list (svex-env-lookup 'next-position out) (svex-env-lookup 'next-committed out)
          (svex-env-lookup 'next-phase out) (svex-env-lookup 'next-fail out))))

(defun fq672-check-transfer (shell-phase)
  (let ((env (cons (cons 'shell-phase shell-phase)
                   '((shell-c . -1) (phase-c . -1) (phase . 0) (elapsed-c . -1) (elapsed . 0)
                     (rl-c . -1) (reset-low . 1) (rr-c . -1) (reset-rise . 1)
                     (ra-c . -1) (reset-after . 1) (clear-c . -1) (clear . 0)
                     (lock-c . -1) (locked . 1) (up-c . -1) (upstream . 0)
                     (fail-c . -1) (shell-fail . 0) (cf-c . -1) (child-fault . 0)
                     (lf-c . -1) (lock-fault . 0) (wd-c . -1) (watchdog . 0)
                     (pub-c . -1) (public-fault . 0) (priv-c . -1) (private-fault . 0)
                     (fault-c . -1) (fault . 0) (nf-c . -1) (norm-fault . 0)
                     (nr-c . -1) (norm-result . 0) (nd-c . -1) (norm-done . 0)
                     (root-c . -1) (root-response . 0) (div-c . -1) (div-response . 0)))))
    (svex-env-lookup 'start-transfer
                     (svtv-run (fq468-final-rms-input-edge) env
                               :include '(start-transfer) :boolvars nil))))

; Replay from a nonzero prefix. The direct hidden-frame path is separate.
(assert-event (equal (fq672-check-admission 3 6 0) '(1 3 6 1)))
(assert-event (equal (fq672-check-admission 6 6 1) '(1 6 6 11)))
; Actual commit outputs are position, committed count, phase and fail.
(assert-event (equal (fq672-check-commit 3 6 1 1) '(3 3 10 0)))
(assert-event (equal (fq672-check-commit 3 6 0 0) '(3 3 31 1)))
(assert-event (equal (fq672-check-commit 3 6 0 1) '(4 4 1 0)))
(assert-event (equal (fq672-check-commit 4 6 0 1) '(5 5 1 0)))
(assert-event (equal (fq672-check-commit 5 6 0 1) '(5 6 11 0)))
(assert-event (equal (fq672-check-commit 0 1 0 1) '(0 1 11 0)))
(assert-event (equal (fq672-check-commit 2047 2048 0 1) '(2047 2048 11 0)))
(assert-event (equal (fq672-check-transfer (caddr (fq672-check-commit 4 6 0 1))) 0))
(assert-event (equal (fq672-check-transfer (caddr (fq672-check-commit 5 6 0 1))) 1))
; Deliberately out-of-bounds cutpoint. This would falsely look like
; the tail if phase 11 alone sufficed without the admission invariant.
(assert-event (equal (fq672-check-commit 6 6 0 1) '(6 7 11 0)))
(value-triple :fq672-native-controls-passed)
