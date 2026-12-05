(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-layer-gain-the-physical-normalization-banks-contain-the-640-trained-layer-coefficients
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc '(6 63)) (unsigned-byte-p 3 ell) (unsigned-byte-p 6 row) (< ell 5))
   (and (unsigned-byte-p 10 (ts-layer-gain-bits pc ell row))
        (equal (logext 10 (ts-layer-gain-bits pc ell row))
           (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape)))))
  (equal (getpropc 'ts-layer-gain-two-fitted-clocks-deliver-the-trained-attention-or-feed-forward-normalization-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let ((weight (svex-eval (ts-head-arithmetic-field :weight) (ts-factor-rising-env hold q (ts-row-state-after prior read)))))
 (implies (ts-layer-gain-fetch-p pc ell row read hold prior)
    (and (unsigned-byte-p 10 weight)
         (equal (logext 10 weight) (acl2::tp-read (ts-layer-gain-address pc ell row) ram (acl2::stories260k-fixed-rom) tape))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-gain-fetch-events-match)
