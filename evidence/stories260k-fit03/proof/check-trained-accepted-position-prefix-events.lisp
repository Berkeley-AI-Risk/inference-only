(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-an-operand-qualified-history-includes-each-shorter-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp k) (natp n) (<= k n) (ts-exp-contacts-p (ts-fb-ticks n 0 pins) prior))
   (ts-exp-contacts-p (ts-fb-ticks k 0 pins) prior)))
  (equal (getpropc 'ts-issue-an-accepted-request-reaches-the-tape-entry-at-each-completed-position-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (model (ts-lpos-model-prefix cached 0 nil tape))
        (k (ts-lpos-prefix-clock cached (- pos cached))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (unsigned-byte-p 7 pos) (<= cached pos) (<= pos limit)
                (natp k) (natp n) (<= k n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p (+ k 520) pins start))
   (ts-lpos-tape-p pos limit (nthcdr k pins) (ts-mp-state-at k pins start)
          (ts-lpos-model-prefix (- pos cached) cached model tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-accepted-position-prefix-events-match)
