(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-rtr-the-eight-rotary-instructions-fetch-the-original-signed-sine-or-cosine-and-hold-it-for-multiplication
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((env (ts-qn-env p prior)) (next (ts-qn-env q (ts-row-state-after prior p)))
        (pos (svex-eval (ts-launch-observe :position) env)) (row (svex-eval (ts-gain-row) env)))
 (implies (and (ts-qn-bits-p p) (ts-rtr-clock-p pc age env))
    (if (equal age 0)
       (equal (logext 16 (svex-eval (ts-rtr-q nil) next)) (acl2::tp-read (ts-rtr-model-address pc pos row) ram (acl2::stories260k-fixed-rom) tape))
       (equal (svex-eval (ts-rtr-q nil) next) (svex-eval (ts-rtr-q nil) env))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-rotary-coefficient-reads-events-match)
