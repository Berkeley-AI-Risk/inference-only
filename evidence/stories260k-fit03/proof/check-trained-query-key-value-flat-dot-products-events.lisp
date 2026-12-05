(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qdata-all-attention-projection-clocks-preserve-the-original-normalized-and-residual-vectors
                   'acl2::untranslated-theorem nil (w state))
         '(let ((next (ts-mp-state-at n pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-end pc)) (unsigned-byte-p 6 probe))
   (and (equal (ts-head-activation-column-word probe next) (ts-head-activation-column-word probe prior))
        (equal (ts-x-word probe next) (ts-x-word probe prior))))))
  (equal (getpropc 'ts-qdata-a-contiguous-row-of-products-accumulates-the-trained-dot-on-the-original-normalized-source
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))
        (after (ts-mp-state-at (ts-qdata-mac-start pc row (+ col n)) pins prior))
        (dst (ts-matrix-div-bank pc)) (dot (acl2::s14-dot-scan (ts-fq-terms n (1- pc) ell row col ram tape) acc)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (natp col) (natp n) (<= (+ col n) 64) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
       (integerp acc) (equal (ts-fr-word dst row start) (loghead 40 acc)) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe after)
     (if (and (equal bank dst) (equal probe row)) (loghead 40 dot) (ts-fr-word bank probe start))))))
  (equal (getpropc 'ts-qdata-after-512-multiply-clocks-the-query-key-or-value-row-contains-its-complete-trained-dot
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((start (ts-mp-state-at (ts-qdata-mac-start pc row 0) pins prior))
        (after (ts-mp-state-at (ts-qdata-mac-start pc row 64) pins prior)) (dst (ts-matrix-div-bank pc)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape) (equal (ts-fr-word dst row start) 0)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe after)
       (if (and (equal bank dst) (equal probe row)) (loghead 40 (ts-fq-dot (1- pc) ell row ram tape)) (ts-fr-word bank probe start))))))
  (equal (getpropc 'ts-qdata-every-clear-on-the-original-history-zeros-its-row-and-preserves-all-other-cells
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((dst (ts-matrix-div-bank pc)) (at (* 8 row)) (start (ts-mp-state-at at pins prior))
        (after (ts-mp-state-at (* 8 (1+ row)) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe after)
        (if (and (equal bank dst) (equal probe row)) 0 (ts-fr-word bank probe start))))))
  (equal (getpropc 'ts-qdata-other-query-key-and-value-cells-retain-their-starting-contents-through-a-dot
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row) (natp col) (<= col 64)
       (or (not (equal bank (ts-matrix-div-bank pc))) (not (equal row probe)))
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc row col) pins prior))
           (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc row 0) pins prior)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-flat-dot-products-events-match)
