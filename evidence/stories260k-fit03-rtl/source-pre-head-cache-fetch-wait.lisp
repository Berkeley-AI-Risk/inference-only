(in-package "SV")
(include-book "source-pre-head-cache-read-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-released-cache-read-site-fetches-at-age-zero-and-disables-both-ports-at-age-one
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((list re ra we &) (s03-pre-head-cache-controls bank pre))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (coord (+ (* 8 (logtail 1 i)) k)))
    (implies (and (member-equal bank '(:kc :vc)) (member-equal age '(0 1))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal re (if (equal age 0) 1 0)) (equal we 0)
           (implies (equal age 0)
             (and (unsigned-byte-p 15 ra)
                  (equal ra (s03-pre-head-cache-reference-address bank j coord ell)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-pre-head-cache-ports-read-and-write-exactly-the-decoded-sites-and-addresses
                            (common (s260-source-configuration)) (pc (if (eq bank :kc) 43 51))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(member-equal (:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-cache-fetch-and-wait-deliver-the-old-data-bit-to-the-issue-contact
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (pc (if (eq bank :kc) 43 51))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (address (s03-pre-head-cache-reference-address bank j (+ (* 8 (logtail 1 i)) k) ell))
       (word (car (s03-measured-paths (list (s03-cache-read-data-path bank)) issue))))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 4 bit)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (and (equal (s03-pre-head-saved-cursor waited) (list 1 0 pc 2 i j k ell pos limit))
           (bitp (s03-cache-selector-saved bank waited))
           (equal (4vec-part-select bit 1 word) (s03-cache-flat-saved-bit bank address bit prior)))))
  :hints (("Goal"
           :use ((:instance s03-a-released-cache-read-site-fetches-at-age-zero-and-disables-both-ports-at-age-one
                            (pin fetch-pin) (age 0))
                 (:instance s03-a-released-cache-read-site-fetches-at-age-zero-and-disables-both-ports-at-age-one
                            (pin wait-pin) (age 1)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (common (s260-source-configuration)) (age 0) (pin fetch-pin) (pc (if (eq bank :kc) 43 51)))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (common (s260-source-configuration)) (age 1) (pin wait-pin) (pc (if (eq bank :kc) 43 51))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-the-configured-source-edge-saves-the-half-of-the-clocked-cache-read (pin fetch-pin))
                 (:instance stories260k-fit03-on-the-clock-after-a-cache-read-the-observed-bit-is-the-old-addressed-data
                            (pin fetch-pin) (next-pin wait-pin))
                 (:instance stories260k-fit03-a-cache-clock-with-both-ports-disabled-holds-each-bit-of-the-output
                            (pin wait-pin) (next-pin issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins fetch-pin))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (common (s260-source-configuration)) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(member-equal (:e equal) (:e bitp) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
