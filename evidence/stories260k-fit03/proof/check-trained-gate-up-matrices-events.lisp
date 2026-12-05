(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-fm-the-physical-clear-initializes-the-entire-gate-or-up-matrix
                   'acl2::untranslated-theorem nil (w state))
         '(let ((cleared (ts-sscan-finish 172 clears prior)))
 (implies (and (member-equal pc '(68 72)) (ts-fc-clear-rows-p 172 (ts-fm-clear-pc pc) 0 clears prior))
    (ts-fm-agrees-p 0 pc ell ram tape cleared))))
  (equal (getpropc 'ts-fm-a-complete-dot-preserves-the-source-and-establishes-the-next-matrix-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-sscan-finish 64 chunks prior)))
 (implies (and (member-equal pc '(68 72)) (natp ell) (unsigned-byte-p 9 row) (< row 172)
               (ts-fm-agrees-p row pc ell ram tape prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
               (ts-fq-run-p 64 pc ell row 0 chunks prior) (unsigned-byte-p 9 probe))
    (and (ts-fm-agrees-p (1+ row) pc ell ram tape after)
         (ts-head-logit-frame-realizes-reference-normalization-p after ram tape)
         (equal (ts-gw-word (not (equal pc 68)) probe after) (ts-gw-word (not (equal pc 68)) probe prior))))))
  (equal (getpropc 'ts-fm-the-matrix-prefix-uses-the-original-source-and-preserves-the-opposite-bank
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-fm-after n rows prior)))
 (implies (and (natp n) (natp row) (<= (+ n row) 172) (member-equal pc '(68 72)) (natp ell)
               (ts-fm-rows-p n row pc ell rows prior) (ts-fm-agrees-p row pc ell ram tape prior)
               (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape) (unsigned-byte-p 9 probe))
   (and (ts-fm-agrees-p (+ n row) pc ell ram tape after)
        (ts-head-logit-frame-realizes-reference-normalization-p after ram tape)
        (equal (ts-gw-word (not (equal pc 68)) probe after) (ts-gw-word (not (equal pc 68)) probe prior))))))
  (equal (getpropc 'ts-fm-a-complete-gate-or-up-matrix-holds-all-172-exact-trained-dots
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((cleared (ts-sscan-finish 172 clears prior)) (products (ts-fm-after 172 rows cleared))
        (word (ts-gw-word (equal pc 68) probe products)))
  (implies (and (member-equal pc '(68 72)) (natp ell) (unsigned-byte-p 9 probe) (< probe 172)
              (ts-fc-clear-rows-p 172 (ts-fm-clear-pc pc) 0 clears prior)
              (ts-head-logit-frame-realizes-reference-normalization-p cleared ram tape)
              (ts-fm-rows-p 172 0 pc ell rows cleared))
   (and (equal (logext 40 word) (ts-fq-dot pc ell probe ram tape))
        (equal word (loghead 40 (ts-fq-dot pc ell probe ram tape)))
        (ts-head-logit-frame-realizes-reference-normalization-p products ram tape)
        (equal (ts-gw-word (not (equal pc 68)) probe products) (ts-gw-word (not (equal pc 68)) probe cleared))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-gate-up-matrices-events-match)
