(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-deadline-no-program-step-can-skip-vocabulary-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
   (let ((next (ts-body-next-coordinate s)))
    (and (equal (nth 9 next) (nth 9 s))
         (or (< (nth 2 next) 99) (equal next (ts-deadline-head-state (nth 9 s))))))))
  (equal (getpropc 'ts-deadline-count-is-the-difference-of-reference-budgets
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
    (equal (ts-deadline-count s)
           (- (ts-deadline-budget s) (ts-deadline-budget (ts-deadline-head-state (nth 9 s)))))))
  (equal (getpropc 'ts-deadline-a-prefix-within-the-count-stays-in-the-body
                   'acl2::untranslated-theorem nil (w state))
         '(implies (<= (len pins) (ts-deadline-count s)) (ts-run-before-head-p s pins)))
  (equal (getpropc 'ts-deadline-program-is-at-head-after-exactly-its-count
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-body-canonical-active-p s)
               (or (< (nth 2 s) 99) (equal s (ts-deadline-head-state (nth 9 s))))
               (equal (len pins) (ts-deadline-count s)))
          (equal (ts-deadline-model-end s pins) (ts-deadline-head-state (nth 9 s)))))
  (equal (getpropc 'ts-deadline-the-reference-difference-is-the-explicit-cached-request-clock
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (unsigned-byte-p 7 first) (unsigned-byte-p 7 limit) (<= first limit))
    (equal (ts-deadline-from-range first limit) (ts-deadline-clocks first limit))))
  (equal (getpropc 'ts-deadline-a-decoded-step-enters-vocabulary-scoring-at-the-explicit-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (loghead 7 (1- (nth 5 regs)))) (after (ts-row-state-after prior (list rst rx)))
        (last-state (ts-deadline-state-after pins after)) (head (ts-row-edge-env next-rst next-rx last-state)))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= cached limit)
                (equal (len pins) (ts-deadline-clocks cached limit)) (ts-run-contacts-p pins after)
                (equal (svex-eval (ts-control-cancel-form) head) 0))
     (and (equal (ts-body-state head) (ts-deadline-head-state limit)) (ts-head-clock-live-mac-p head)
          (equal (svex-eval (ts-head-clock-field :row) head) 0)
          (equal (svex-eval (ts-head-clock-field :column) head) 0)
          (equal (svex-eval (ts-head-clock-field :age) head) 0)))))))

(assert-event
 (equal (list (ts-deadline-clocks 0 0) (ts-deadline-clocks 1 1)
              (ts-deadline-clocks 127 127) (ts-deadline-clocks 0 127))
        '(2670520 2682680 4214840 438824080)))

(in-package "ACL2")
(value-triple :sampled-fitted-scoring-deadline-events-match)
