(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-cell-signed-scaling-is-exactly-the-original-program-multiply-and-rounded-divide
                   'acl2::untranslated-theorem nil (w state))
         '(and (signed-byte-p 31 (ts-cell-ref-scale word)) (equal (logext 40 (ts-scw-scaled word)) (ts-cell-ref-scale word))))
  (equal (getpropc 'ts-cell-the-next-score-or-the-exponential-loop-follows-after-144-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(implies (ts-cell-entry head col ell pos limit pins prior)
   (ts-resreg-state-p (ts-scale-next 46 7 head col ell pos limit) (nth 144 pins) (ts-mp-state-at 144 pins prior))))
  (equal (getpropc 'ts-cell-the-144-clock-scale-and-maximum-block-computes-the-updated-head-and-preserves-every-other-head
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)) (row (logapp 7 col head)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (unsigned-byte-p 4 probe) (member-equal bank '(:max :sum)))
  (equal (ts-ahead-word bank width probe (ts-mp-state-at 144 pins prior))
     (if (and (equal bank :max) (equal probe head)) (ts-hmax-word (ts-ahead-word :max 48 head prior) (ts-scw-scaled (ts-ard-word :score row prior)))
       (ts-ahead-word bank width probe prior))))))
  (equal (getpropc 'ts-cell-the-144-clock-block-replaces-only-its-selected-score
                   'acl2::untranslated-theorem nil (w state))
         '(let ((row (logapp 7 col head)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (unsigned-byte-p 40 (ts-ard-word :score row prior)) (unsigned-byte-p 10 probe))
   (equal (ts-ard-word :score probe (ts-mp-state-at 144 pins prior))
      (if (equal probe row) (ts-scw-scaled (ts-ard-word :score row prior)) (ts-ard-word :score probe prior))))))
  (equal (getpropc 'ts-cell-the-physical-score-and-head-maximum-are-the-original-program-results
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((row (logapp 7 col head)) (score (ts-ard-word :score row prior)) (maximum (ts-ahead-word :max 48 head prior))
        (next (ts-mp-state-at 144 pins prior)) (scaled (ts-cell-ref-scale score)))
 (implies (and (ts-cell-entry head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (and (equal (logext 40 (ts-ard-word :score row next)) scaled)
        (equal (logext 48 (ts-ahead-word :max 48 head next)) (acl2::tp-value :max (list (list :immediate (logext 48 maximum)) (list :immediate scaled))))))))
  (equal (getpropc 'ts-cell-every-causal-score-has-its-complete-144-clock-instruction-window-at-the-specified-time
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-cell-start head col pos)))
 (implies (and (ts-cell-loop-p ell pos limit pins prior) (ts-cell-coordinates-p head col ell pos limit))
   (ts-cell-entry head col ell pos limit (nthcdr k pins) (ts-mp-state-at k pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-original-score-and-maximum-block-events-match)
