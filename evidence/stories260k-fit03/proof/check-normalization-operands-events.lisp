(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-nw-the-reached-engine-supplies-the-entire-row-clock-history
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (natp slot) (natp stop) (<= stop 152) (equal (+ slot (len pins)) stop)
               (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p pins prior)
               (ts-nw-aligned-p slot row pos (car (append pins future)) prior))
      (and (ts-nw-pin-history-p slot pins prior)
           (ts-nw-aligned-p stop row pos (car future) (ts-row-replay pins prior)))))
  (equal (getpropc 'ts-nw-the-126-clocks-of-division-satisfy-the-complete-window
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (equal (len digits) 63) (equal (len held) 60)
               (ts-nw-pin-history-p 18 (ts-qn-window-pins issue digits terminal held store) prior))
          (ts-qn-window-p issue digits terminal held store prior)))
  (equal (getpropc 'ts-nw-the-saturation-scalar-comes-from-the-independent-division
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prep (ts-nw-prep parts)) (word (ts-frame-saturation-input clip prep prior)))
 (implies (and (ts-nw-layout-p parts) (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (ts-run-contacts-p prep prior)
               (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-nw-operands-p parts prior))
       (and (unsigned-byte-p 64 word) (equal (logext 64 word) (ts-nw-reference-division parts prior))))))
  (equal (getpropc 'ts-nw-the-reached-row-writes-the-rounded-and-clipped-activation
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((prep (ts-nw-prep parts)) (after (ts-frame-next-row clip prep prior)))
  (implies (and (unsigned-byte-p 6 row) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
                (ts-nw-aligned-p 0 row pos (car prep) prior) (ts-nw-row-p parts clip prior))
    (and (equal (ts-body-current future after) (ts-frame-after-row row pos))
         (equal (ts-head-activation-column-word probe after)
                (if (equal probe row) (ts-nw-reference-activation parts prior) (ts-head-activation-column-word probe prior)))))))
  (equal (getpropc 'ts-nw-all-sixty-four-physical-activations-equal-the-rounded-and-clipped-issued-operands
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((sections (ts-nw-sections rows)) (pins (ts-frame-row-pins sections)) (after (ts-row-replay pins prior)))
  (implies (and (equal (len rows) 64) (unsigned-byte-p 7 pos) (unsigned-byte-p 6 probe)
                (ts-nw-rows-p rows prior) (ts-nw-aligned-p 0 0 pos (car (ts-nw-prep (caar rows))) prior))
     (and (equal (len pins) 9728) (equal (ts-body-current future after) (list 1 0 98 0 0 0 0 0 pos pos))
          (equal (ts-head-activation-column-word probe after) (ts-nw-column-activation probe 0 rows prior))))))
  (equal (getpropc 'ts-nw-the-issued-numerators-and-denominators-establish-the-trained-vocabulary-frame
                   'acl2::untranslated-theorem nil (w state))
         '(let ((after (ts-row-replay (ts-frame-row-pins (ts-nw-sections rows)) prior)))
 (implies (and (equal (len rows) 64) (unsigned-byte-p 7 pos) (ts-nw-rows-p rows prior)
               (ts-nw-aligned-p 0 0 pos (car (ts-nw-prep (caar rows))) prior)
               (ts-nw-issued-operands-realize-normalization-p rows prior normalized tape))
       (ts-head-logit-frame-realizes-reference-normalization-p after normalized tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-normalization-operands-events-match)
