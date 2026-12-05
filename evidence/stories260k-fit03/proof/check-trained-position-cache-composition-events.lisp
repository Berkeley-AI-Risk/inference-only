(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-lpos-the-fifth-projection-receives-the-executable-vectors-at-every-position
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((when (ts-lpos-fifth-projection-clock pos)) (out (ts-mp-state-at when pins prior))
        (ref (ts-fj-layer-state 24 4 pos (ts-lpos-fifth-layer-entry pos ram tape) tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape)
                (ts-nc-live-window-p (ts-lpos-end-clock pos) pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-src-input-vector-agrees-p 55 out ref tape)
        (ts-resreg-state-p (ts-outwalk-coordinate 55 0 4 pos limit) (nth when pins) out)))))
  (equal (getpropc 'ts-lpos-the-complete-position-delivers-the-executable-activation-and-advances-the-cache
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((n (ts-lpos-end-clock pos)) (out (ts-mp-state-at n pins prior))
        (ref (ts-lpos-model-output pos ram tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (ts-nc-live-window-p n pins prior))
   (and (ts-ref-x-ram-agrees-p out ref tape) (ts-kframe-cache-prefix-agrees-p pos 5 out ref tape)
        (ts-tailroot-state-p (ts-pc-coordinate 89 8 63 4 pos limit) (nth n pins) out)
        (ts-dual-lut-ready-p out)))))
  (equal (getpropc 'ts-lpos-a-completed-position-supplies-the-next-tape-entry
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((k (ts-lpos-end-clock pos)) (after (ts-mp-state-at k pins prior)) (tail (nthcdr k pins))
        (model (ts-lpos-model-output pos ram tape)))
  (implies (and (ts-lpos-tape-p pos limit pins prior ram tape) (< pos limit)
       (ts-nc-live-window-p (+ k 520) pins prior)
       (unsigned-byte-p 9 (nth (1+ pos) tape)) (equal (ts-ti-word (1+ pos) after) (nth (1+ pos) tape)))
   (ts-lpos-tape-p (1+ pos) limit tail after model tape))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-position-cache-composition-events-match)
