(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-every-elapsed-qualified-prefix-ends-at-a-canonical-pre-scoring-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (s (ts-body-state (ts-mp-env-at n pins start))))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (natp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start) (ts-nc-live-window-p n pins start))
    (and (ts-body-canonical-active-p s) (< (nth 2 s) 99)))))
  (equal (getpropc 'ts-issue-the-completed-final-position-supplies-the-reached-final-normalizer-operand
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((entry (ts-lpos-end-clock limit))
        (offset (+ 674 (* 152 row)))
        (env (ts-mp-env-at (+ entry offset) pins prior)))
   (implies (and (unsigned-byte-p 7 limit) (natp row) (< row 64)
                 (ts-lpos-tape-p limit limit pins prior ram tape)
                 (ts-nc-live-window-p (+ entry (1+ offset)) pins prior))
     (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))
  (equal (getpropc 'ts-issue-the-accepted-request-establishes-the-final-normalizer-operand
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-lpos-launched-state rst rx prior))
        (limit (ts-lpos-request-limit regs))
        (env (ts-mp-env-at n pins start)) (s (ts-body-state env)))
  (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                (posp n) (< n (ts-lpos-request-before-scoring-clock cached limit))
                (ts-exp-contacts-p (ts-fb-ticks n 0 pins) start)
                (ts-nc-live-window-p (1+ n) pins start)
                (equal (nth 2 s) 96) (equal (nth 3 s) 2))
    (and (ts-exp-source-ready-p env) (ts-div-source-ready-p env)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-reached-final-normalizer-issue-events-match)
