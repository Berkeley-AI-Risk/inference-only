(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-issue-the-budget-difference-for-an-in-layer-site-is-its-position-relative-clock
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((s (list 1 0 pc age i j k ell pos limit))
        (local (ts-issue-local-program-budget pc age i j k ell pos)))
   (implies (and (natp ell) (< ell 5) (natp pc) (<= 2 pc) (< pc 90)
           (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
           (consp (acl2::m5d-local-blocks pc (acl2::m5d-region-blocks pc ell pos))))
     (equal (- (ts-deadline-budget (ts-run-initial pos limit)) (ts-deadline-budget s))
        (+ 520 (* ell (ts-lfront-layer-clock pos)) (- (ts-issue-layer-start-budget pos) local))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-arithmetic-program-clock-budget-events-match)
