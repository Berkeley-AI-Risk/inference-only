(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-run-source-domain-implies-the-physical-counter-widths
                   'acl2::untranslated-theorem nil (w state))
         '(let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (s14-progress-domain s) (< pc 99))
   (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 9 i) (unsigned-byte-p 8 j)
        (unsigned-byte-p 3 k) (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)))))
  (equal (getpropc 'ts-run-domain-preserved-by-the-program
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-body-canonical-active-p s) (< (nth 2 s) 99))
          (ts-body-canonical-active-p (ts-body-next-coordinate s))))
  (equal (getpropc 'ts-run-one-clock-preserves-the-coordinate-agreement
                   'acl2::untranslated-theorem nil (w state))
         '(let ((next (ts-row-state-after prior (car pins))))
  (implies (and (consp pins) (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
                (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   (and (equal (ts-body-current (cdr pins) next) (ts-body-next-coordinate s))
        (ts-body-canonical-active-p (ts-body-next-coordinate s))))))
  (equal (getpropc 'ts-run-bounded-coordinates-through-the-whole-model-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal s (ts-body-current pins prior)) (ts-body-canonical-active-p s)
               (ts-run-before-head-p s pins) (ts-run-contacts-p pins prior))
   (equal (ts-body-physical-coordinates pins prior) (ts-body-program-coordinates s pins))))
  (equal (getpropc 'ts-run-decoded-step-establishes-the-model-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached)
   (equal (ts-body-current pins (ts-row-state-after prior (list rst rx)))
          (ts-run-initial cached (loghead 7 (1- (nth 5 regs)))))))
  (equal (getpropc 'ts-run-accepted-step-follows-the-reference-up-to-scoring
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((first cached) (limit (loghead 7 (1- (nth 5 regs)))) (s (ts-run-initial first limit))
        (after (ts-row-state-after prior (list rst rx))))
  (implies (and (ts-run-accepted-step-p rst rx prior receiver regs transmitter cached) (<= first limit)
                (ts-run-before-head-p s pins) (ts-run-contacts-p pins after))
      (equal (ts-body-physical-coordinates pins after) (ts-body-program-coordinates s pins)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-step-schedule-events-match)
