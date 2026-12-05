(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-tape-an-enabled-fitted-store-updates-only-the-current-tape-length
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env pin prior)) (slot (svex-eval (ts-launch-word 8 "length" nil) env))
        (word (svex-eval (ts-cdf-tape-payload) env)))
 (implies (and (ts-qn-bits-p pin) (unsigned-byte-p 8 slot) (unsigned-byte-p 8 pos)
               (unsigned-byte-p 9 word) (equal (svex-eval (ts-lpos-tape-write-contact) env) 1))
   (equal (ts-ti-word pos (ts-row-state-after prior pin))
      (if (equal pos slot) word (ts-ti-word pos prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-physical-write-events-match)
