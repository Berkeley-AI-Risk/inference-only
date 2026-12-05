(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-gain-the-last-sixty-four-physical-rom-words-are-the-trained-normalization-gains
                   'acl2::untranslated-theorem nil (w state))
         '(implies (unsigned-byte-p 6 i)
      (and (unsigned-byte-p 10 (ts-gain-gather 10 0 i)) (equal (logext 10 (ts-gain-gather 10 0 i)) (nth (+ 259968 i) (s14-fixed-weight-words))))))
  (equal (getpropc 'ts-gain-two-fitted-clocks-deliver-the-trained-normalization-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((read (ts-qn-env p prior)) (hold (ts-factor-rising-env p q prior))
        (issue (ts-factor-rising-env q r (ts-row-state-after prior p))) (row (svex-eval (ts-gain-row) read))
        (word (svex-eval (ts-head-arithmetic-field :weight) issue)))
  (implies (and (ts-qn-bits-p p) (ts-qn-bits-p q) (ts-gain-clock-p 0 read) (ts-gain-clock-p 1 hold))
    (and (equal word (ts-gain-gather 10 0 row)) (unsigned-byte-p 10 word)
         (equal (logext 10 word) (nth (+ 259968 row) (s14-fixed-weight-words)))))))
  (equal (getpropc 'ts-gain-the-reached-row-issues-its-own-trained-normalization-coefficient
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((pins (ts-nw-prep parts)) (word (svex-eval (ts-head-arithmetic-field :weight) (ts-mp-env-at 2 pins prior))))
 (implies (and (ts-nw-layout-p parts) (ts-run-contacts-p pins prior) (ts-nw-aligned-p 0 row pos (car pins) prior)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos))
          (and (unsigned-byte-p 10 word) (equal word (ts-gain-gather 10 0 row)) (equal (logext 10 word) (nth (+ 259968 row) (s14-fixed-weight-words)))))))
  (equal (getpropc 'ts-gain-the-reached-normalization-row-uses-the-trained-gain-directly-from-fixed-rom
                   'acl2::untranslated-theorem nil (w state))
         '(let ((prep (ts-nw-prep parts)))
  (implies (and (ts-nw-layout-p parts) (equal (len clip) 8) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
        (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-run-contacts-p prep prior) (ts-run-contacts-p clip (ts-row-replay prep prior))
        (unsigned-byte-p 16 (svex-eval (ts-factor-x) (ts-mp-env-at 2 prep prior)))
        (unsigned-byte-p 47 (ts-mp-denominator parts prior)) (posp (ts-mp-denominator parts prior)))
   (equal (ts-head-activation-column-word probe (ts-frame-next-row clip prep prior))
          (if (equal probe row) (ts-gain-reference-activation row parts prior) (ts-head-activation-column-word probe prior))))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-gain-events-match)
