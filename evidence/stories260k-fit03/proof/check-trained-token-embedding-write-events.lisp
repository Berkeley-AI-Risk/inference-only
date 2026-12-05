(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ew-eight-embedding-clocks-write-the-trained-token-coordinate-and-preserve-every-other-x-cell
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((token (svex-eval (ts-ew-token nil) (ts-mp-env-at 0 pins prior)))
        (expected (acl2::tp-read (list :rom :emb 0 token row) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-ew-window-p 8 row pins prior) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe))
    (and (equal (ts-x-word probe (ts-mp-state-at 8 pins prior))
               (if (equal probe row) (loghead 16 expected) (ts-x-word probe prior)))
         (equal (svex-eval (ts-ew-token nil) (ts-mp-env-at 8 pins prior)) token)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-token-embedding-write-events-match)
