(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-a-canonical-variable-site-has-the-physical-loop-geometry
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (nth 2 s)) (age (nth 3 s)) (i (nth 4 s)) (j (nth 5 s))
       (k (nth 6 s)) (ell (nth 7 s)) (pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (ts-issue-variable-site-p pc age))
   (and (ts-issue-site-geometry-p pc i j k pos)
        (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
        (< ell 5) (<= pos limit) (implies (equal pc 96) (and (equal pos limit) (equal ell 0)))))))
  (equal (getpropc 'ts-issue-the-variable-site-coordinate-determines-the-request-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pc (nth 2 s)) (age (nth 3 s)) (pos (nth 8 s)) (limit (nth 9 s)))
  (implies (and (ts-body-canonical-active-p s) (ts-issue-variable-site-p pc age)
                (unsigned-byte-p 7 first) (<= first pos))
    (equal (- (ts-deadline-budget (ts-run-initial first limit)) (ts-deadline-budget s))
           (ts-issue-coordinate-clock first s)))))
  (equal (getpropc 'ts-issue-the-next-fitted-variable-operand-is-at-its-certified-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((limit (ts-lpos-request-limit regs))
        (start (ts-lpos-launched-state rst rx prior))
        (history (ts-fb-ticks n 0 pins))
        (s (ts-body-state (ts-mp-env-at n pins start))))
   (implies (and (ts-lpos-request-entry-p rst rx prior receiver regs transmitter cached pins tape)
                 (posp n) (<= n (ts-lpos-request-before-scoring-clock cached limit))
                 (ts-nc-live-window-p n pins start)
                 (ts-exp-contacts-p history start)
                 (ts-issue-variable-site-p (nth 2 s) (nth 3 s)))
     (and (ts-body-canonical-active-p s)
          (equal (ts-issue-coordinate-clock cached s) n)
          (<= cached (nth 8 s))
          (equal (nth 9 s) limit)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-variable-issue-clock-binding-events-match)
