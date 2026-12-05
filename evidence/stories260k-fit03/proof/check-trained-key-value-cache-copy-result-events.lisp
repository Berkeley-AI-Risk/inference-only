(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-kcopy-the-physical-write-data-is-the-original-physical-key-or-value-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-fr-word (ts-kcopy-bank pc) row prior)))
  (implies (and (member-equal pc '(38 39)) (ts-kcopy-window 8 pc row ell pos pins prior) (unsigned-byte-p 40 word))
    (equal (svex-eval (ts-kport-word) (ts-mp-env-at 7 pins prior)) word))))
  (equal (getpropc 'ts-kcopy-the-eight-clock-copy-updates-only-its-own-cache-word-from-the-original-source-row
                   'acl2::untranslated-theorem nil (w state))
         '(let ((word (ts-fr-word (ts-kcopy-bank pc) row prior)))
 (implies (and (member-equal pc '(38 39)) (ts-kcopy-window 8 pc row ell pos pins prior)
       (unsigned-byte-p 40 word) (booleanp v) (bitp b) (natp p) (< p 16) (unsigned-byte-p 14 probe))
    (equal (ts-kcell-bit v b p probe (ts-mp-state-at 8 pins prior))
       (if (and (equal pc (if v 39 38)) (equal b (if (< ell 4) 0 1)) (equal probe (ts-kport-index ell pos row)))
             (4vec-part-select p 1 word) (ts-kcell-bit v b p probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-key-value-cache-copy-result-events-match)
