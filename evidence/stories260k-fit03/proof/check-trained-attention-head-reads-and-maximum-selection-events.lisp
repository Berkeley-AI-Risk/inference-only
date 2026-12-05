(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-hraw-two-fitted-clocks-deliver-the-original-maximum-or-sum-for-the-selected-head
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((bk (ts-hraw-bank pc)) (word (ts-ahead-word bk (ts-ahead-width bk) (ts-hraw-index pc row) prior)))
  (implies (and (ts-hraw-read-p pc row r h prior) (unsigned-byte-p (ts-ahead-width bk) word))
   (equal (svex-eval (ts-hraw-q bk nil) (ts-factor-rising-env h issue (ts-row-state-after prior r))) word))))
  (equal (getpropc 'ts-hmax-the-signed-maximum-of-the-two-original-memory-words-reaches-the-store
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior))
   (equal (ts-ahead-data :max 48 (ts-mp-env-at 7 pins prior)) (ts-hmax-original head col prior))))
  (equal (getpropc 'ts-hmax-the-head-maxima-and-sums-remain-unchanged-through-every-scaling-clock-before-the-maximum-store
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)))
 (implies (and (ts-scw-entry pc head col ell pos limit pins prior) (member-equal pc '(44 45 46)) (member-equal bank '(:max :sum))
       (natp n) (<= n (ts-scale-clocks pc)) (or (not (equal pc 46)) (not (equal bank :max)) (<= n 7)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at n pins prior)) (ts-ahead-word bank width probe prior)))))
  (equal (getpropc 'ts-hmax-the-eight-maximum-clocks-update-one-head-and-preserve-all-other-physical-maximum-and-sum-rows
                   'acl2::untranslated-theorem nil (w state))
         '(let ((width (ts-ahead-width bank)))
 (implies (and (ts-scw-entry 46 head col ell pos limit pins prior) (ts-hmax-inputs head col prior) (member-equal bank '(:max :sum)) (unsigned-byte-p 4 probe))
   (equal (ts-ahead-word bank width probe (ts-mp-state-at 8 pins prior))
      (if (and (equal bank :max) (equal probe head)) (ts-hmax-original head col prior) (ts-ahead-word bank width probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-attention-head-reads-and-maximum-selection-events-match)
