(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rc-eight-clocks-write-the-original-mul-result
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc (ts-rc-sites :mul)) (ts-rc-rotary-read-p pc bank index pins prior))
   (equal (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 8 pins prior))
          (loghead 64 (+ 0 (ts-rc-model-product pc bank index pins prior ram tape))))))
  (equal (getpropc 'ts-rc-eight-clocks-write-the-original-sub-result
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc (ts-rc-sites :sub)) (ts-rc-rotary-read-p pc bank index pins prior)
               (unsigned-byte-p 64 (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
   (equal (svex-eval (ts-norm-a "b_q" nil) (ts-mp-env-at 8 pins prior))
          (loghead 64 (- (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior)) (ts-rc-model-product pc bank index pins prior ram tape))))))
  (equal (getpropc 'ts-rc-eight-clocks-write-the-original-add-result
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc (ts-rc-sites :add)) (ts-rc-rotary-read-p pc bank index pins prior)
               (unsigned-byte-p 64 (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior))))
   (equal (svex-eval (ts-norm-a "c_q" nil) (ts-mp-env-at 8 pins prior))
          (loghead 64 (+ (svex-eval (ts-norm-a "a_q" nil) (ts-mp-env-at 0 pins prior)) (ts-rc-model-product pc bank index pins prior ram tape))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-multiply-writebacks-events-match)
