(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos-each-tape-word-is-unchanged-on-a-fitted-edge-with-no-tape-store
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-qn-env pin prior)))
 (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 7 pos)
               (equal (svex-eval (ts-lpos-tape-write-contact) env) 0))
   (equal (ts-ti-word pos (ts-row-state-after prior pin)) (ts-ti-word pos prior)))))
  (equal (getpropc 'ts-lpos-the-tape-snapshot-and-live-pre-scoring-prefix-supply-the-terminal-position
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (- limit start)) (k (ts-lpos-prefix-clock start n))
        (st (ts-mp-state-at k pins prior)) (tail (nthcdr k pins))
        (physical-prefix (ts-fb-ticks k 0 pins)))
  (implies (and (ts-lpos-tape-p start limit pins prior ram tape)
       (ts-lpos-tape-snapshot-p start limit prior tape)
       (equal coord (ts-body-current physical-prefix prior)) (ts-body-canonical-active-p coord)
       (ts-run-before-head-p coord physical-prefix) (ts-run-contacts-p physical-prefix prior)
       (equal (svex-eval (ts-control-phase-form) (ts-qn-env (nth 0 pins) prior)) 0)
       (ts-nc-live-window-p (+ k 520) pins prior))
     (ts-lpos-tape-p limit limit tail st (ts-lpos-model-prefix n start ram tape) tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-step-tape-retention-events-match)
