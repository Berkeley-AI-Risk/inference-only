(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rmodel-the-physical-pair-formula-is-the-original-reference-rotation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((pair (acl2::s14-rotated-pair x y cosine sine)))
 (implies (and (signed-byte-p 16 x) (signed-byte-p 16 y) (signed-byte-p 16 sine) (signed-byte-p 16 cosine))
     (equal (ts-rpair-result odd (loghead 40 x) (loghead 40 y) sine cosine)
            (loghead 40 (if odd (cadr pair) (car pair)))))))
  (equal (getpropc 'ts-rmodel-both-original-rope-blocks-give-the-two-rotated-elements-at-layer-block-15
                   'acl2::untranslated-theorem nil (w state))
         '(let ((out (ts-fj-layer-state 15 ell pos ram tape)) (pair (ts-rmodel-start-pair bank row ell pos ram tape)))
 (implies (and (member-equal bank '(:q :k)) (natp row) (< row (acl2::s14-rope-pair-count bank)) (natp pos))
    (and (equal (ts-rmodel-read bank (* 2 row) out tape) (car pair))
         (equal (ts-rmodel-read bank (+ 1 (* 2 row)) out tape) (cadr pair))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-original-model-meaning-events-match)
