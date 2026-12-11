(in-package "SV")
(include-book "source-sampled-head-owner-pin"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-actual-head-age-and-busy-contacts-are-the-saved-cursor-fields
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior)))
    (and (equal (s260-core-pin "age" pre) (nth 2 cursor))
         (equal (s03-head-contact "busy" pre) (car cursor))))
  :hints (("Goal"
           :use stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
           :in-theory (union-theories '(s03-measured-paths s03-head-contact s260-core-pin s260-pin nth
                                        cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-live-head-ghost-gets-one-or-more-active-busy-clocks
  (implies (s03-head-live-cursor-p cursor) (equal (car cursor) 1))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p)))))

(defthmd stories260k-fit03-a-released-head-clock-starts-its-read-group-at-fetch-and-retains-its-measured-rows
  (b* (((mv & pre &) (s03-trained-work-edge prior pins))
       ((mv & & after-ghost) (s03-observe-sampled-source-edge prior pins edge ghost))
       ((mv & & reads &) (s03-observed-core-edge prior pins (car ghost) (cadr ghost)))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (s03-head-reset-released-and-not-cancelled-p pre)
                  (equal (car (s03-service-sampler-state prior)) 0))
      (equal after-ghost (list (car ghost) (append (if (equal (nth 2 cursor) 0) nil (cadr ghost)) reads)))))
  :hints (("Goal"
           :use ((:instance s03-the-source-sampler-with-saved-phase-zero-has-no-completion-strobe
                            (common (s260-source-configuration)))
                 (:instance s03-the-actual-head-age-and-busy-contacts-are-the-saved-cursor-fields
                            (common (s260-source-configuration)))
                 (:instance s03-the-live-head-ghost-gets-one-or-more-active-busy-clocks (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-observe-sampled-source-edge s03-observed-core-edge
                                        s03-sampled-observer-next-ownership s03-trained-work-edge
                                        s03-head-reset-released-and-not-cancelled-p s03-measured-paths s03-head-contact s260-pin
                                        mv-nth cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
