(in-package "SV")
(include-book "source-embedding-slot-result"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-token-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-activation-bank"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-weight-interpretation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-physical-embedding-weight-holds-from-the-post-read-to-the-issue-pre-edge
  (b* (((mv next & post) (s03-work-edge (s03-source-edge-environment prior read-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment next issue-pin common))))
    (equal (s03-head-contact "weight_q" issue) (s03-head-contact "weight_q" post)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "weight_q"))) (pins read-pin))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "weight_q"))) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior read-pin common))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact s03-measured-paths (:e svar)
                                          (:e s03-contact-saved-state-check-p) cons-equal car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-encoded-embedding-weight-and-alu-result-fit-their-ports
  (and (unsigned-byte-p 10 (loghead 10 value))
       (unsigned-byte-p 64 (loghead 64 value))
       (equal (4vec-zero-ext 16 (loghead 64 value)) (loghead 16 value)))
  :hints (("Goal"
           :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::unsigned-byte-p-of-loghead bitops::loghead-of-loghead-1)))))

(local (defthmd s03-a-five-clock-embedding-work-segment-has-an-issue-pin
  (implies (equal (len pins) 5) (consp pins))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-the-released-embedding-fetch-issue-and-retirement-write-the-trained-activation-word
  (b* ((common (s260-source-configuration))
       ((mv after-fetch fetch &) (s03-trained-work-edge prior fetch-pin))
       ((mv after-wait waiting &) (s03-trained-work-edge after-fetch read-pin))
       (before-retire (s03-service-state-after-pins work after-wait common))
       ((mv next retire &) (s03-trained-work-edge before-retire retire-pin))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor 1 7 lane pos limit))
       (token (car (s03-saved-scalar-words t prior)))
       (coefficient (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 9 token)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car read-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work after-wait common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0))
      (and (equal (s03-physical-pre-normalization-x-word lane next) (loghead 16 coefficient))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                            (pc 1) (wait-pin read-pin) (common (s260-source-configuration)))
                 stories260k-fit03-two-measured-embedding-clocks-deliver-the-retired-tape-token-to-the-trained-rom-read
                 (:instance s03-the-physical-embedding-weight-holds-from-the-post-read-to-the-issue-pre-edge
                            (prior (mv-nth 0 (s03-trained-work-edge prior fetch-pin))) (issue-pin (car work))
                            (common (s260-source-configuration)))
                 (:instance s03-the-fitted-embedding-coefficient-sign-extends-to-the-exact-reference-activation
                            (token (car (s03-saved-scalar-words t prior))))
                 (:instance s03-the-encoded-embedding-weight-and-alu-result-fit-their-ports
                            (value (acl2::tp-read (list :rom :emb 0 (car (s03-saved-scalar-words t prior)) lane)
                                                  ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance s03-a-five-clock-embedding-work-segment-has-an-issue-pin (pins work))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                            (pins work) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) read-pin))))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pc 1) (age 2) (pins (car work)) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) read-pin))))
                 (:instance stories260k-fit03-a-physical-embedding-issue-saves-the-sign-extended-trained-weight-in-the-simple-alu
                            (pins (car work)) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) read-pin))))
                 (:instance s03-five-released-opening-work-clocks-deliver-the-issued-word-to-the-measured-retirement
                            (pc 1) (common (s260-source-configuration))
                            (word (loghead 64 (acl2::tp-read (list :rom :emb 0 (car (s03-saved-scalar-words t prior)) lane)
                                                            ram (acl2::stories260k-fixed-rom) tape)))
                            (prior (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) read-pin))))
                 (:instance stories260k-fit03-a-physical-embedding-clock-updates-only-the-retiring-activation-lane-with-the-measured-result
                            (pins retire-pin) (common (s260-source-configuration)) (age 7) (store 1) (probe lane)
                            (prior (s03-service-state-after-pins work
                                     (mv-nth 0 (s03-trained-work-edge (mv-nth 0 (s03-trained-work-edge prior fetch-pin)) read-pin))
                                     (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge
                                          unsigned-byte-p integer-range-p natp (:e bitp) (:e expt) (:e <) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-eight-released-embedding-clocks-write-the-exact-trained-activation-and-advance-the-lane
  (b* ((common (s260-source-configuration))
       (next (s03-service-state-after-pins pins prior common))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor 1 7 lane pos limit))
       (token (car (s03-saved-scalar-words t prior)))
       (coefficient (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (unsigned-byte-p 9 token) (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (equal (s03-physical-pre-normalization-x-word lane next) (loghead 16 coefficient))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use ((:instance s03-an-eight-pin-uncancelled-source-slot-splits-at-the-physical-issue-and-retirement-boundaries
                            (common (s260-source-configuration)))
                 (:instance s03-the-released-embedding-fetch-issue-and-retirement-write-the-trained-activation-word
                            (fetch-pin (car pins)) (read-pin (cadr pins))
                            (work (take 5 (cddr pins))) (retire-pin (car (nthcdr 5 (cddr pins))))))
           :in-theory (set-difference-theories (union-theories '(s03-trained-work-edge) (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
