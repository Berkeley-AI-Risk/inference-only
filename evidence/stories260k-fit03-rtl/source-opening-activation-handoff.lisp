(in-package "SV")
(include-book "source-core-opening-tape-copy"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-empty-embedding-prefix-does-not-require-initialized-scratch-storage
  (s03-embedding-activation-prefix-matches-p 0 saved token ram tape)
  :hints (("Goal"
           :expand ((s03-embedding-activation-prefix-matches-p 0 saved token ram tape))
           :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-first-eight-pins-retain-the-two-measured-tape-intake-pins
  (implies (and (true-listp pins) (<= 8 (len pins)))
    (and (equal (car (take 8 pins)) (car pins))
         (equal (cadr (take 8 pins)) (cadr pins))))
  :hints (("Goal" :cases ((consp pins) (consp (cdr pins))) :in-theory (enable take len) :do-not-induct t))))

(defthm stories260k-fit03-the-520-released-opening-clocks-deliver-the-logical-token-and-all-64-trained-activations
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 0 0 0 0 0 0 pos limit))
       (end (list 1 0 2 0 0 0 0 0 pos limit))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior (car pins)))
       ((mv & waiting &) (s03-trained-work-edge after-fetch (cadr pins)))
       (token (nth pos tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 520)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (bitp (cadr (car pins))) (bitp (cadr (cadr pins)))
                  (s03-binary-tape-write-address-p fetch) (s03-binary-tape-write-address-p waiting)
                  (s03-saved-tape-matches-logical-tape-p tape prior) (< pos (len tape)) (unsigned-byte-p 9 token))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (car (s03-saved-scalar-words t next)) token)
           (s03-embedding-activation-prefix-matches-p 64 next token ram tape))))
  :hints (("Goal"
           :use ((:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 8) (common (s260-source-configuration)))
                 s03-the-first-eight-pins-retain-the-two-measured-tape-intake-pins
                 (:instance stories260k-fit03-eight-released-opening-copy-clocks-store-the-logical-tape-token-and-reach-the-embedding-loop
                            (pins (take 8 pins)))
                 (:instance s03-the-empty-embedding-prefix-does-not-require-initialized-scratch-storage
                            (saved (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration)))
                            (token (nth pos tape)))
                 (:instance stories260k-fit03-the-released-embedding-run-populates-the-reference-activation-lanes-and-holds-the-logical-token
                            (lane 0) (n 64) (pins (nthcdr 8 pins))
                            (prior (s03-service-state-after-pins (take 8 pins) prior (s260-source-configuration)))))
           :in-theory (union-theories '(s03-embedding-scan-cursor (:e natp) (:e <) (:e equal)
                                        (:e binary-+) (:e binary-*) (:e unary--))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
