(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fq-a-gate-or-up-row-accumulates-the-trained-dot-on-the-original-normalized-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-sscan-finish n chunks prior)) (dot (acl2::s14-dot-scan (ts-fq-terms n pc ell row col ram tape) acc)))
 (implies (and (natp n) (member-equal pc '(68 72)) (booleanp gatep) (unsigned-byte-p 9 probe) (unsigned-byte-p 9 row)
      (integerp acc) (ts-fq-run-p n pc ell row col chunks prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
      (equal (ts-gw-word (equal pc 68) row prior) (loghead 40 acc)))
    (and (ts-head-logit-frame-realizes-reference-normalization-p after ram tape)
         (equal (ts-gw-word gatep probe after)
           (if (and (equal gatep (equal pc 68)) (equal probe row)) (loghead 40 dot) (ts-gw-word gatep probe prior)))))))
  (equal (getpropc 'ts-fq-the-executable-gate-and-up-projects-scale-their-signed-dot-products
                   'acl2::untranslated-theorem nil (w state))
         '(let ((dot (ts-fq-dot pc ell row ram tape)) (out (ts-fq-model-output pc ell pos ram tape)))
 (implies (and (member-equal pc '(68 72)) (natp row) (< row 172) (natp ell)
               (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
    (and (signed-byte-p 40 dot) (signed-byte-p 33 dot)
       (equal (acl2::tp-read (list (ts-fq-output-bank pc) row) out (acl2::stories260k-fixed-rom) tape)
              (acl2::s14-saturated-ratio dot 512))))))
  (equal (getpropc 'ts-fq-a-cleared-gate-or-up-row-contains-the-exact-trained-dot-after-all-64-multiplies
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((out (ts-sscan-finish 64 chunks prior)) (dot (ts-fq-dot pc ell row ram tape)))
 (implies (and (member-equal pc '(68 72)) (unsigned-byte-p 9 row) (< row 172) (natp ell)
         (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
         (ts-fq-run-p 64 pc ell row 0 chunks prior) (equal (ts-gw-word (equal pc 68) row prior) 0))
    (and (equal (ts-gw-word (equal pc 68) row out) (loghead 40 dot))
         (equal (logext 40 (ts-gw-word (equal pc 68) row out)) dot)
         (ts-head-logit-frame-realizes-reference-normalization-p out ram tape)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-gate-up-dot-products-events-match)
