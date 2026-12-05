(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ing-the-physical-embedding-memory-agrees-with-the-original-two-position-blocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after (ts-mp-state-at 520 pins prior)) (rom (acl2::stories260k-fixed-rom))
        (model (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram rom tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))
      (ts-ref-x-ram-agrees-p after model tape))))
  (equal (getpropc 'ts-ing-the-10904-clocks-from-tape-intake-to-the-first-query-projection-produce-the-original-trained-input
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((rom (acl2::stories260k-fixed-rom))
        (embedded (acl2::tp-run-plan (take 2 (acl2::tp-position pos)) ram rom tape))
        (model (ts-midframe-program 6 0 pos embedded tape)) (after (ts-mp-state-at 10904 pins prior)))
  (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (<= pos limit)
        (ts-tailroot-state-p (ts-ed-coordinate 0 pos limit) (nth 0 pins) prior) (ts-dual-lut-ready-p prior)
        (ts-nc-live-window-p 10904 pins prior) (unsigned-byte-p 9 (nth pos tape)) (equal (ts-ti-word pos prior) (nth pos tape)))
   (and (ts-head-logit-frame-realizes-reference-normalization-p after model tape) (ts-ref-x-ram-agrees-p after model tape)
       (ts-matrix-aligned-p 10 0 0 0 0 pos limit (ts-mp-env-at 10904 pins prior))
       (ts-ff-frame-aux-p after) (ts-dual-lut-ready-p after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-tape-to-first-query-history-events-match)
