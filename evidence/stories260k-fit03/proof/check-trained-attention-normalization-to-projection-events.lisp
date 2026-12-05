(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-vnp-the-output-projection-reads-the-low-sixteen-bits-of-the-same-physical-attention-word
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-ac-source-word nil column prior)
        (4vec-concat 16 (ts-ard-word :att column prior) 0)))
  (equal (getpropc 'ts-vnp-all-64-normalized-attention-lanes-reach-the-output-projection-input
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (+ (ts-vwalk-span pos) 8192)) (out (ts-mp-state-at end pins prior))
        (quotient (s14-div-result-word
           (loghead 64 (logext 56 (ts-vdot-fold (1+ pos) (logtail 3 column) (loghead 3 column) ell prior)))
           (ts-ahead-word :sum 40 (logtail 3 column) prior)))
        (lane (ts-ac-source-word nil column out)))
  (implies (and (ts-vframe-entry-p ell pos limit pins prior) (ts-vdot-inputs-through 7 pos 7 ell pos prior)
        (ts-vns-heads-ready-p 8 prior) (ts-nc-live-window-p end pins prior) (unsigned-byte-p 6 column))
      (and (unsigned-byte-p 16 lane) (equal lane (loghead 16 quotient))
           (equal (logext 16 lane) (logext 16 quotient))
           (ts-resreg-state-p (ts-awalk-point 53 0 0 0 0 ell pos limit) (nth end pins) out)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-normalization-to-projection-events-match)
