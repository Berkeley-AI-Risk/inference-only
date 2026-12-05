(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rdiv-a-single-rotary-instruction-entry-determines-every-divider-phase
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (natp i) (< i 128))
   (and (ts-qn-bits-p (nth i pins)) (ts-rdiv-phase-p pc i (ts-mp-env-at i pins prior)))))
  (equal (getpropc 'ts-rdiv-one-rotary-instruction-entry-writes-the-rounded-original-scalar-after-128-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((raw (svex-eval (ts-rd-dest pc nil) (ts-qn-env (nth 0 pins) prior)))
        (word (svex-eval (ts-rd-dest pc nil) (ts-qn-env future (ts-mp-state-at 128 pins prior)))))
  (implies (and (ts-ri-entry-p pc row ell pos limit pins prior) (member-equal pc *ts-rd-sites*) (unsigned-byte-p 64 raw))
    (and (equal word (s14-div-result-word raw 16384)) (unsigned-byte-p 64 word)
     (equal (logext 64 word) (acl2::tp-value :div (list (list :immediate (logext 64 raw)) (list :immediate 16384))))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-divider-instruction-history-events-match)
