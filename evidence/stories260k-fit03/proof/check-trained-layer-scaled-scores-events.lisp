(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lscale-the-executable-score-fits-and-rescales-to-the-reference-probability-input
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((doc (ts-lscale-reference-dot head col ell ram tape))
        (scaled (acl2::s14-scaled-score doc))
        (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-latt-score-inputs-agree-p ell pos prior ram tape) (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos)
            (ts-latt-point-p head col 0 pos))
   (and (signed-byte-p 40 doc)
        (equal (acl2::tp-read (list :score head col) after (acl2::stories260k-fixed-rom) tape) scaled)
        (acl2::s14-mag-at-most scaled 11863040) (signed-byte-p 40 scaled)))))
  (equal (getpropc 'ts-lscale-the-fitted-datapath-computes-the-executable-scaled-score-for-every-causal-position
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-latt-point-p head col 0 pos))
    (equal (logext 40 (ts-aframe-score head col (ts-mp-state-at end pins prior)))
           (acl2::tp-read (list :score head col) after (acl2::stories260k-fixed-rom) tape)))))
  (equal (getpropc 'ts-lscale-the-exponential-entry-has-the-folded-maximum-zero-sum-and-controller
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (original (ts-mp-state-at n pins prior)) (out (ts-mp-state-at end pins prior)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (unsigned-byte-p 3 head))
    (and (equal (ts-ahead-word :max 48 head out) (ts-grid-max-fold (1+ pos) head original))
         (equal (ts-ahead-word :sum 40 head out) 0)
         (ts-resreg-state-p (ts-scale-point 47 0 0 0 ell pos limit) (nth end pins) out)))))
  (equal (getpropc 'ts-lscale-the-exponential-entry-retains-the-original-value-cache-and-residual
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-awalk-span pos)) (end (+ n (ts-scale-span pos)))
        (out (ts-mp-state-at end pins prior)))
  (implies (ts-lscale-origin-p ell pos limit pins prior ram tape)
    (and (equal (ts-kbus-original t head col inner ell out) (ts-kbus-original t head col inner ell prior))
         (implies (unsigned-byte-p 6 probe) (equal (ts-x-word probe out) (ts-x-word probe prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-scaled-scores-events-match)
