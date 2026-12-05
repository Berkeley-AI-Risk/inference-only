(in-package "SV")

(assert-event
 (and
  (equal (getpropc 'ts-midflat-the-row-record-replays-exactly-its-152-consecutive-original-pin-samples
                   'acl2::untranslated-theorem nil (w state))
         '(equal (ts-midframe-pins (ts-midflat-record pins)) (ts-fb-ticks 152 0 pins)))
  (equal (getpropc 'ts-midflat-one-controller-entry-supplies-the-control-and-address-hypotheses-of-the-trained-row
                   'acl2::untranslated-theorem nil (w state))
         '(implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
               (unsigned-byte-p 48 (ts-ff-frame-sum prior)))
    (ts-midkeep-row-clocks-p (ts-midflat-record pins) base ell row prior)))
  (equal (getpropc 'ts-midflat-one-normalization-row-writes-the-reference-coordinate-on-the-same-152-clocks
                   'acl2::untranslated-theorem nil (w state))
         '(let* ((after (ts-mp-state-at 152 pins prior)) (word (ts-head-activation-column-word probe after)))
  (implies (and (ts-midslot-entry-p base row ell pos limit pins prior) (ts-midslot-contacts-p 152 pins prior)
      (unsigned-byte-p 48 (ts-ff-frame-sum prior)) (ts-midkeep-inputs-p ram tape prior) (unsigned-byte-p 6 probe))
    (and (equal word (if (equal row probe) (loghead 16 (ts-midframe-program-value base ell pos row ram tape))
                           (ts-head-activation-column-word probe prior)))
         (ts-midkeep-inputs-p ram tape after)))))))

(in-package "ACL2")
(value-triple :sampled-fitted-trained-layer-normalization-physical-row-events-match)
