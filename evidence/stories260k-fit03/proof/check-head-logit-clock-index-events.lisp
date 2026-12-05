(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-head-logit-indexed-edge-follows-the-live-prefix
                   'acl2::untranslated-theorem nil (w state))
         '(let ((first (ts-head-arithmetic-slot-env 0 pins prior))
                 (env (ts-head-arithmetic-slot-env n pins prior)))
             (implies (and (natp n) (< n (len pins)) (natp pos)
                           (ts-head-clock-live-mac-p first)
                           (equal (ts-head-clock-position first) pos)
                           (ts-head-clock-uncanceled-window-p pins prior pos))
                      (and (bitp (car (nth n pins))) (bitp (cadr (nth n pins)))
                           (ts-head-clock-live-mac-p env)
                           (equal (ts-head-clock-position env) (+ pos n))))))
  (equal (getpropc 'ts-head-logit-indexed-issue-reads-the-trained-weight-and-retained-frame
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((first (ts-head-arithmetic-slot-env 0 pins prior))
                  (issue (ts-head-arithmetic-slot-env (+ 2 n) pins prior))
                  (column (loghead 6 (logtail 3 (+ pos n))))
                  (weight (svex-eval (ts-head-arithmetic-field :weight) issue)))
             (implies (and (natp n) (< (+ 2 n) (len pins)) (natp pos)
                           (ts-head-clock-live-mac-p first)
                           (equal (ts-head-clock-position first) pos)
                           (ts-head-clock-uncanceled-window-p pins prior pos)
                           (equal (loghead 3 (+ pos n)) 0))
                      (and (unsigned-byte-p 10 weight)
                           (equal (logext 10 weight)
                                  (nth (ts-head-logit-position-model-index (+ pos n)) (s14-fixed-weight-words)))
                           (equal (svex-eval (ts-head-arithmetic-field :norm) issue)
                                  (ts-head-activation-column-word column prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-head-logit-clock-index-events-match)
