(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-scw-a-score-instruction-entry-determines-every-controller-and-engine-state-through-retirement
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-scw-entry pc head col ell pos limit pins prior) (natp i) (<= i (ts-scale-clocks pc)))
   (and (ts-resreg-state-p (ts-scw-slot pc i head col ell pos limit) (nth i pins) (ts-mp-state-at i pins prior))
        (implies (< i (ts-scale-clocks pc))
          (and (ts-qn-bits-p (nth i pins)) (equal (svex-eval (ts-control-cancel-form) (ts-mp-env-at i pins prior)) 0))))))
  (equal (getpropc 'ts-scw-the-original-score-instruction-entry-fixes-the-clock-and-memory-contacts
                   'acl2::untranslated-theorem nil (w state))
         '(let ((env (ts-mp-env-at i pins prior)))
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (natp i) (< i (ts-scale-clocks pc)))
  (and (ts-qn-bits-p (nth i pins)) (ts-factor-clock-p pc i env) (ts-qa-clock-p env) (equal (svex-eval (ts-gain-row) env) head)
       (implies (and (bitp i) (member-equal pc '(44 46))) (ts-ard-clock-p :score pc i head col 0 env))
       (implies (and (equal pc 45) (equal i 127)) (ts-aw-addr-p 45 head col 0 env))))))
  (equal (getpropc 'ts-scw-from-its-original-instruction-entry-the-multiply-scales-the-selected-score
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-ard-word :score (logapp 7 col head) prior)))
 (implies (and (ts-scw-entry 44 head col ell pos limit pins prior) (unsigned-byte-p 40 word))
   (equal (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 8 pins prior)) (ts-scm-product word)))))
  (equal (getpropc 'ts-scw-the-score-division-entry-determines-every-divider-phase
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-scw-div-phase-p i (ts-mp-env-at i pins prior)))))
  (equal (getpropc 'ts-scw-from-its-original-entry-the-divider-rewrites-one-score-and-preserves-every-other-row-for-all-128-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((raw (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
 (implies (and (ts-scw-entry 45 head col ell pos limit pins prior) (unsigned-byte-p 64 raw) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 128 pins prior))
      (if (equal probe (logapp 7 col head)) (loghead 40 (s14-div-result-word raw 8388608)) (ts-ard-word :score probe prior))))))
  (equal (getpropc 'ts-scw-the-136-fitted-clocks-scale-the-original-score-and-preserve-all-other-1023-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((row (logapp 7 col head)))
 (implies (and (ts-scw-pair-entry head col ell pos limit pins prior) (unsigned-byte-p 40 (ts-ard-word :score row prior)) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 136 pins prior))
      (if (equal probe row) (ts-scw-scaled (ts-ard-word :score row prior)) (ts-ard-word :score probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-score-scaling-instruction-history-events-match)
