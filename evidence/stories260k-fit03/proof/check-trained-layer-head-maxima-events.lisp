(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lmax-the-fitted-head-maximum-matches-the-executable-probability-state
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((end (+ (ts-awalk-span pos) (ts-scale-span pos))) (out (ts-mp-state-at end pins prior))
        (rom (acl2::stories260k-fixed-rom)) (after (ts-lscale-reference-after ell pos ram tape)))
  (implies (and (ts-lscale-origin-p ell pos limit pins prior ram tape) (ts-lmax-initial-reference-p head ram tape)
                (unsigned-byte-p 3 head))
    (equal (logext 48 (ts-ahead-word :max 48 head out)) (acl2::tp-read (list :max head) after rom tape)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-head-maxima-events-match)
