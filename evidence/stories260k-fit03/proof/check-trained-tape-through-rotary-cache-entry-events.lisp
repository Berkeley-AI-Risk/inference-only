(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rbind-the-14592-clock-rotation-delivers-the-original-layer-program-at-cache-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (natp ell) (natp pos) (ts-rbind-lane-p bank probe)
          (ts-rbind-inputs-p bank probe ell pos ram tape prior))
  (equal (ts-fr-word bank probe (ts-mp-state-at 14592 pins prior))
     (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 ell pos ram tape) tape)))))
  (equal (getpropc 'ts-rbind-the-first-109464-clocks-deliver-the-original-trained-rotated-queries-and-keys-at-cache-entry
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (ts-rbind-lane-p bank probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at 109464 pins prior))
       (loghead 40 (ts-rmodel-read bank probe (ts-fj-layer-state 15 0 pos (ts-qjoin-embedded pos ram tape) tape) tape)))))
  (equal (getpropc 'ts-rbind-the-two-reference-rotations-preserve-the-value-and-activation-arrays
                   'acl2::untranslated-theorem nil (w state))
         '(implies (member-equal bank '(:v :x :n))
   (equal (ts-rmodel-read bank i (ts-fj-layer-state 15 ell pos ram tape) tape)
          (ts-rmodel-read bank i (ts-fj-layer-state 13 ell pos ram tape) tape))))
  (equal (getpropc 'ts-rbind-the-first-109464-clocks-deliver-the-original-values-and-reach-the-cache-copy
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-mp-state-at 109464 pins prior)) (layer-ram (ts-qjoin-embedded pos ram tape)))
 (implies (and (ts-rbind-tape-entry-p pos limit pins prior tape) (unsigned-byte-p 5 probe))
   (and (equal (ts-fr-word :v probe out) (loghead 40 (ts-rmodel-read :v probe (ts-fj-layer-state 15 0 pos layer-ram tape) tape)))
        (ts-resreg-state-p (list 1 0 38 0 0 0 0 0 pos limit) (nth 109464 pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-through-rotary-cache-entry-events-match)
