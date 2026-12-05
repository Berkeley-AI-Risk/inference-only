(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rflat-the-rotation-history-contains-the-original-product-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-ri-offset pc row)) (op (ts-ri-acc-op pc)) (a (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at k pins prior)))
     (state (ts-mp-state-at k pins prior)) (value (ts-ri-accumulate op a (ts-ri-product pc row pos state ram tape))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit)
           (member-equal pc *ts-rtr-sites*) (unsigned-byte-p 40 (ts-fr-word (ts-rq-bank pc) (ts-rq-index pc row) state))
           (or (eq op :mul) (unsigned-byte-p 64 a)))
     (equal (svex-eval (ts-norm-a (ts-rc-dest op) nil) (ts-mp-env-at (+ k 8) pins prior)) value))))
  (equal (getpropc 'ts-rflat-the-rotation-history-contains-the-rounded-scalar-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-ri-offset pc row)) (raw (svex-eval (ts-rd-dest pc nil) (ts-mp-env-at k pins prior)))
        (v (svex-eval (ts-rd-dest pc nil) (ts-mp-env-at (+ k 128) pins prior))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal pc *ts-rd-sites*) (unsigned-byte-p 64 raw))
    (and (equal v (s14-div-result-word raw 16384)) (unsigned-byte-p 64 v)))))
  (equal (getpropc 'ts-rflat-the-rotation-history-contains-the-saturated-cell-write
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-ri-offset pc row)) (v (svex-eval (ts-rs-scalar pc nil nil) (ts-mp-env-at k pins prior))))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal pc *ts-rs-sites*)
     (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (unsigned-byte-p 64 v))
   (equal (ts-fr-word bank probe (ts-mp-state-at (+ k 8) pins prior))
        (if (and (eq bank (ts-rs-bank pc)) (equal probe (ts-rs-cell-index pc row)))
              (ts-rs-reference pc v) (ts-fr-word bank probe (ts-mp-state-at k pins prior)))))))
  (equal (getpropc 'ts-rflat-the-rotation-history-retains-each-unwritten-projection
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (member-equal bank *ts-qa-banks*) (unsigned-byte-p 9 probe) (ts-rkeep-cell-p pc row bank probe)) (equal (ts-fr-word bank probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-fr-word bank probe (ts-mp-state-at k pins prior))))))
  (equal (getpropc 'ts-rflat-the-rotation-history-retains-each-unwritten-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (unsigned-byte-p 6 probe)) (and (equal (ts-x-word probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-x-word probe (ts-mp-state-at k pins prior))) (equal (ts-head-activation-column-word probe (ts-mp-state-at (+ k (ts-ri-length pc)) pins prior)) (ts-head-activation-column-word probe (ts-mp-state-at k pins prior)))))))
  (equal (getpropc 'ts-rflat-the-rotation-history-retains-each-unwritten-scalar
                   'acl2::untranslated-theorem nil (w state))
         '(let ((k (ts-ri-offset pc row)))
 (implies (and (ts-rkeep-rotation-p ell pos limit pins prior) (ts-rwalk-legal pc 0 row ell pos limit) (booleanp b) (member-equal pc (ts-rr-scalar-sites b)) (unsigned-byte-p 64 (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at k pins prior)))) (equal (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at (+ k (ts-ri-length pc)) pins prior)) (svex-eval (ts-rr-scalar b nil) (ts-mp-env-at k pins prior))))))
  (equal (getpropc 'ts-rpair-both-saturation-inputs-come-from-the-original-pair-and-trained-sine-and-cosine
                   'acl2::untranslated-theorem nil (w state))
         '(let ((b (ts-rpair-register bank row 288 "b_q" pins prior)) (c (ts-rpair-register bank row 296 "c_q" pins prior)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior)
      (unsigned-byte-p 40 (ts-rpair-input bank row 0 0 pins prior)) (unsigned-byte-p 40 (ts-rpair-input bank row 0 1 pins prior)))
    (and (equal b (s14-div-result-word (ts-rpair-initial-dividend bank row nil pos pins prior ram tape) 16384))
         (equal c (s14-div-result-word (ts-rpair-initial-dividend bank row t pos pins prior ram tape) 16384))
         (unsigned-byte-p 64 b) (unsigned-byte-p 64 c)))))
  (equal (getpropc 'ts-rpair-all-304-clocks-rotate-both-original-cells-and-preserve-every-other-projection-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let ((x (ts-rpair-input bank row 0 0 pins prior)) (y (ts-rpair-input bank row 0 1 pins prior))
       (sine (ts-rpair-coefficient t pos row ram tape)) (cosine (ts-rpair-coefficient nil pos row ram tape)))
 (implies (and (ts-rpair-live-p bank row ell pos limit pins prior) (unsigned-byte-p 40 x) (unsigned-byte-p 40 y)
      (member-equal observed *ts-qa-banks*) (unsigned-byte-p 9 probe))
    (equal (ts-rpair-word bank row 304 observed probe pins prior)
        (cond ((and (eq observed bank) (equal probe (logapp 1 1 row))) (ts-rpair-result t x y sine cosine))
              ((and (eq observed bank) (equal probe (logapp 1 0 row))) (ts-rpair-result nil x y sine cosine))
              (t (ts-rpair-word bank row 0 observed probe pins prior)))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-pair-on-original-history-events-match)
