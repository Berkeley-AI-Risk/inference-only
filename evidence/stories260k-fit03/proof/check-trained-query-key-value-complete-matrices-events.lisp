(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-qmat-the-clear-sweep-zeros-exactly-its-visited-rows
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-rows pc))
      (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe (ts-mp-state-at (* 8 n) pins prior))
      (if (and (equal bank (ts-matrix-div-bank pc)) (< probe n)) 0 (ts-fr-word bank probe prior)))))
  (equal (getpropc 'ts-qmat-every-completed-row-contains-its-trained-dot-and-the-unvisited-rows-are-zero
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (natp n) (<= n (ts-qwalk-rows pc))
        (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qdata-mac-start pc n 0) pins prior))
          (ts-qmat-prefix-word n pc ell bank probe ram tape prior))))
  (equal (getpropc 'ts-qmat-at-the-first-division-all-attention-rows-contain-their-trained-dots
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qdata-entry-p pc ell pos limit pins prior)
        (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qwalk-mac-end pc) pins prior))
          (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
            (loghead 40 (ts-fq-dot (1- pc) ell probe ram tape)) (ts-fr-word bank probe prior)))))
  (equal (getpropc 'ts-qmat-each-scaled-row-on-the-original-history-stores-the-rounded-and-clipped-original-accumulator
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-qdata-scale-start pc row)) (st (ts-mp-state-at k pins prior)) (dst (ts-matrix-div-bank pc))
        (raw (ts-fr-word dst row st)) (after (ts-mp-state-at (ts-qdata-scale-start pc (1+ row)) pins prior)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-qdata-address-p pc row)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 40 raw))
   (equal (ts-fr-word bank probe after)
      (if (and (equal bank dst) (equal row probe)) (loghead 40 (ts-pd-model-clip (ts-qv-rounded pc raw))) (ts-fr-word bank probe st))))))
  (equal (getpropc 'ts-qmat-the-whole-clear-multiply-and-scale-pass-installs-the-complete-trained-attention-projection
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
        (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
   (equal (ts-fr-word bank probe (ts-mp-state-at (ts-qwalk-end pc) pins prior))
      (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
           (ts-qmat-projected-word pc ell probe ram tape) (ts-fr-word bank probe prior)))))
  (equal (getpropc 'ts-qmat-the-physical-projection-contains-the-original-executable-program-results
                   'acl2::untranslated-theorem nil (w state))
         '(let ((st (ts-mp-state-at (ts-qwalk-end pc) pins prior)) (out (ts-qmat-model-output pc ell pos ram tape)))
 (implies (and (ts-qdata-entry-p pc ell pos limit pins prior) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape)
       (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe))
  (equal (ts-fr-word bank probe st)
    (if (and (equal bank (ts-matrix-div-bank pc)) (< probe (ts-qwalk-rows pc)))
      (loghead 40 (acl2::tp-read (list bank probe) out (acl2::stories260k-fixed-rom) tape)) (ts-fr-word bank probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-query-key-value-complete-matrices-events-match)
