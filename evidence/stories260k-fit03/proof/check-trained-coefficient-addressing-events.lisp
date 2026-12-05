(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-wr-the-eight-weighted-instructions-read-the-address-and-bank-of-the-fitted-coordinate
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-mw-sites*) (member-equal mode '(:address :select :enable))
           (ts-factor-clock-p pc 0 env) (ts-wr-coordinates-p pc env))
    (equal (svex-eval (ts-wr-observe mode) env) (svex-eval (ts-wr-read-reference pc mode) env))))
  (equal (getpropc 'ts-wr-every-projection-reads-the-low-address-and-one-hot-bank-of-its-reference-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((index (ts-wr-model-address pc env)) (bank (loghead 4 (logtail 14 index))))
 (implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 0 env) (ts-wr-coordinates-p pc env))
   (and (equal (svex-eval (ts-head-weight-read-address) env) (loghead 14 index))
        (equal (svex-eval (ts-head-weight-selector t) env) bank)
        (equal (svex-eval (ts-head-weight-port-enables) env) (ash 1 bank))))))
  (equal (getpropc 'ts-wr-any-of-the-sixteen-selected-rom-banks-supplies-the-actual-multiplier-weight
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal bank '(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15))
             (unsigned-byte-p 10 (svex-eval (ts-head-weight-bank-word bank) env))
             (equal (svex-eval (ts-head-weight-selector nil) env) bank))
   (equal (svex-eval (ts-head-arithmetic-field :weight) env) (svex-eval (ts-head-weight-bank-word bank) env))))
  (equal (getpropc 'ts-wr-the-clock-after-each-weight-read-holds-the-bank-selector-and-disables-all-rom-reads
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (member-equal pc *ts-mw-sites*) (ts-factor-clock-p pc 1 env))
   (and (equal (svex-eval (ts-head-weight-selector t) env) (svex-eval (ts-head-weight-selector nil) env))
        (equal (svex-eval (ts-head-weight-port-enables) env) 0))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-coefficient-addressing-events-match)
