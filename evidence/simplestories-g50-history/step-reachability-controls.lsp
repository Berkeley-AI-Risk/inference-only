(in-package "SV")

; Native compiled RTL evaluations. Apart from the first reset, these
; deliberately control register values and shell interfaces. Leave both
; transfer decoders and replay_is_needed connected in every case.
(acl2::set-slow-alist-action nil)
(defun fq676-control-inputs (fields settings)
  (if (endp fields)
      nil
    (let ((var (cadar fields)))
      (list* (cons (caddar fields) -1)
             (cons var (or (cdr (assoc-eq var settings)) 0))
             (fq676-control-inputs (cdr fields) settings)))))

(defun fq676-check-edge (regs settings)
  (let* ((env (append
               (fq676-control-inputs
                *fq676-contacts*
                (append (pairlis$ (strip-cadrs *fq676-registers*) regs)
                        settings '((locked . 1) (matching . 1))))
               '((reset-low-c . -1) (reset-low . 1) (reset-rise-c . -1) (reset-rise . 1)
                 (reset-after-c . -1) (reset-after . 1) (clear-low-c . -1) (clear-rise-c . -1))
               (list (cons 'clear-low (or (cdr (assoc-eq 'clear-low settings)) 0))
                     (cons 'clear-rise (or (cdr (assoc-eq 'clear-rise settings)) 0)))))
         (out (svtv-run (fq676-step-ports) env
                        :include '(step-take need-replay next-phase next-fail next-owner
                                   next-tape next-committed next-position)
                        :boolvars nil)))
    (list (svex-env-lookup 'step-take out) (svex-env-lookup 'need-replay out)
          (svex-env-lookup 'next-phase out) (svex-env-lookup 'next-fail out)
          (svex-env-lookup 'next-owner out) (svex-env-lookup 'next-tape out)
          (svex-env-lookup 'next-committed out) (svex-env-lookup 'next-position out))))

(defun fq676-reset-regs ()
  (let ((out (svtv-run (fq676-step-ports) '((board-low . 0) (board-rise . 0) (board-after . 0))
                       :include '(next-phase next-fail next-owner next-tape next-committed next-position)
                       :boolvars nil)))
    (list (svex-env-lookup 'next-phase out) (svex-env-lookup 'next-fail out)
          (svex-env-lookup 'next-owner out) (svex-env-lookup 'next-tape out)
          (svex-env-lookup 'next-committed out) (svex-env-lookup 'next-position out))))

; Output order is STEP, replay, phase, fail, owner, tape, committed, position.
(assert-event (equal (fq676-reset-regs) '(0 0 0 0 0 0)))
(assert-event (equal (car (fq676-check-edge (fq676-reset-regs) '((step-valid . 1)))) 0))
(defconst *fq676-after-append*
  (cddr (fq676-check-edge (fq676-reset-regs) '((append-valid . 1)))))
(assert-event (equal *fq676-after-append* '(0 0 0 1 0 0)))
(assert-event (equal (fq676-check-edge *fq676-after-append* '((step-valid . 1)))
                     '(1 1 1 0 0 1 0 0)))
(assert-event (equal (fq676-check-edge *fq676-after-append* '((step-valid . 1) (private-fault . 1)))
                     '(1 1 31 1 0 1 0 0)))

; A final commit can make the counts equal. Publication then adds one
; before the token can be consumed. The hidden bit cannot defeat replay.
(assert-event (equal (cddr (fq676-check-edge '(10 0 0 6 5 5) '((next-match . 1))))
                     '(11 0 0 6 6 5)))
(assert-event (fq676-shell-invariant 11 0 0 6 6 5))
(defconst *fq676-published*
  (cddr (fq676-check-edge '(21 0 0 6 6 5) '((complete . 1) (winner . 378)))))
(assert-event (equal *fq676-published* '(22 0 0 7 6 5)))
(assert-event (equal (cddr (fq676-check-edge *fq676-published* nil)) *fq676-published*))
(defconst *fq676-back-at-idle*
  (cddr (fq676-check-edge *fq676-published* '((token-take . 1)))))
(assert-event (equal *fq676-back-at-idle* '(0 0 0 7 6 5)))
(assert-event (equal (fq676-check-edge *fq676-back-at-idle* '((step-valid . 1) (hidden . 1)))
                     '(1 1 1 0 0 7 6 6)))

; An isolated bad idle cut really can take the bypass, which is why
; reset reachability matters even when the admission check succeeds.
(assert-event (not (fq676-shell-invariant 0 0 0 6 6 5)))
(assert-event (equal (fq676-check-edge '(0 0 0 6 6 5) '((step-valid . 1) (hidden . 1)))
                     '(1 0 11 0 0 6 6 6)))

; CLEAR during a live embedding request drains before returning empty.
(defconst *fq676-draining*
  (cddr (fq676-check-edge '(3 0 1 7 6 6) '((clear-low . 1) (clear-rise . 1)))))
(assert-event (equal *fq676-draining* '(23 0 1 0 0 0)))
(assert-event (equal (cddr (fq676-check-edge *fq676-draining* '((embed-busy . 1))))
                     *fq676-draining*))
(assert-event (equal (cddr (fq676-check-edge *fq676-draining* '((cleared . 1))))
                     (fq676-reset-regs)))

; The last legal generated token leaves a 2049-entry tape, too long for STEP.
(assert-event (equal (cddr (fq676-check-edge '(21 0 0 2048 2048 2047)
                                            '((complete . 1) (winner . 378))))
                     '(22 0 0 2049 2048 2047)))
(assert-event (equal (car (fq676-check-edge '(0 0 0 2049 2048 2047)
                                           '((step-valid . 1) (hidden . 1)))) 0))
(value-triple :fq676-native-controls-passed)
