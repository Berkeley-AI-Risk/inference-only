(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-ti-the-token-ingest-instruction-captures-the-original-physical-tape-cell
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-ti-entry-p pos limit pins prior) (unsigned-byte-p 9 (ts-ti-word pos prior)))
    (equal (ts-ed-token-at 8 pins prior) (ts-ti-word pos prior))))
  (equal (getpropc 'ts-ti-the-520-clocks-from-a-live-tape-cell-through-embedding-deliver-its-complete-trained-vector
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((token (ts-ti-word pos prior)) (after (ts-mp-state-at 520 pins prior))
        (expected (acl2::tp-read (list :rom :emb 0 token probe) ram (acl2::stories260k-fixed-rom) tape)))
  (implies (and (ts-ed-entry-p pos limit pins prior) (unsigned-byte-p 9 token) (unsigned-byte-p 6 probe))
    (and (equal (ts-ed-token-at 520 pins prior) token) (equal (ts-x-word probe after) (loghead 16 expected))
         (ts-tailroot-state-p (list 1 0 2 0 0 0 0 0 pos limit) (nth 520 pins) after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-physical-tape-to-embedding-events-match)
