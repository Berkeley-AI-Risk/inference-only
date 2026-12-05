(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ff-a-scaling-write-installs-the-next-trained-output-and-preserves-all-unvisited-dots
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(68 72)) (natp ell) (unsigned-byte-p 9 row) (< row 172)
       (ts-ff-scale-record-p (1+ pc) row rec prior) (ts-head-logit-frame-realizes-reference-normalization-p original ram tape)
       (ts-ff-scaled-p row pc ell pos ram tape prior))
   (ts-ff-scaled-p (1+ row) pc ell pos ram tape (ts-pr-run-record rec prior))))
  (equal (getpropc 'ts-ff-a-scaling-sweep-advances-the-entire-output-prefix-and-retains-the-other-banks
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-pr-after n records prior)) (opposite (not (equal pc 68))))
 (implies (and (member-equal pc '(68 72)) (natp ell) (natp n) (natp row) (<= (+ n row) 172)
      (ts-head-logit-frame-realizes-reference-normalization-p original ram tape)
      (ts-ff-scaling-p n row pc records prior) (ts-ff-scaled-p row pc ell pos ram tape prior)
      (unsigned-byte-p 9 probe) (unsigned-byte-p 6 column))
    (and (ts-ff-scaled-p (+ n row) pc ell pos ram tape after)
         (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
         (equal (ts-x-word column after) (ts-x-word column prior))
         (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))
  (equal (getpropc 'ts-ff-each-complete-projection-installs-the-trained-output-and-preserves-its-original-inputs
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-ff-project-after clears rows scales prior)) (opposite (not (equal pc 68))))
 (implies (and (ts-ff-project-p pc ell clears rows scales prior) (natp ell) (unsigned-byte-p 9 probe) (< probe 172)
               (unsigned-byte-p 6 column) (ts-head-logit-frame-realizes-reference-normalization-p prior ram tape))
   (and (equal (ts-gw-word (equal pc 68) probe after) (loghead 40 (ts-ff-bank-value pc ell pos probe ram tape)))
        (equal (ts-gw-word opposite probe after) (ts-gw-word opposite probe prior))
        (equal (ts-x-word column after) (ts-x-word column prior))
        (equal (ts-head-activation-column-word column after) (ts-head-activation-column-word column prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-gate-up-projections-events-match)
