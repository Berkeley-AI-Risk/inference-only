(in-package "SV")
(include-book "source-sampled-pre-head-embedding-wait-token"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-work-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-rom"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-embedding-weight-at-issue-is-the-physical-post-wait-register
  (b* ((common (s260-source-configuration))
       ((mv next & post) (s03-work-edge (s03-source-edge-environment before-wait wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment next issue-pin common))))
    (equal (s03-head-contact "weight_q" issue) (s03-head-contact "weight_q" post)))
  :hints (("Goal"
           :use ((:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (prior before-wait) (paths '(("core" . "weight_q"))) (pins wait-pin)
                            (common (s260-source-configuration)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths '(("core" . "weight_q"))) (pins issue-pin)
                            (prior (mv-nth 0 (s03-work-edge
                                             (s03-source-edge-environment before-wait wait-pin (s260-source-configuration)))))
                            (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact s03-measured-paths (:e s03-contact-saved-state-check-p)
                                          (:e svar) car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthm s03-a-loghead-ten-coefficient-has-exactly-the-required-width
  (unsigned-byte-p 10 (loghead 10 word))
  :hints (("Goal"
           :use ((:instance bitops::unsigned-byte-p-of-loghead
                            (bitops::size 10) (bitops::size1 10) (bitops::i word)))
           :in-theory (union-theories '((:e natp) (:e nfix) (:e <) (:e equal)) (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-released-embedding-intake-installs-the-exact-ten-bit-trained-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (state-at-wait (mv-nth 0 (acl2::ts-core-clock rom sampled)))
       (tape (acl2::tp-get :tape state-at-wait))
       (token (ifix (nth pos tape)))
       (word (acl2::tp-read (list :rom :emb 0 token lane) (acl2::tp-get :ram state-at-wait) rom tape)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pos)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (and (equal (s03-head-contact "weight_q" issue) (loghead 10 word))
           (unsigned-byte-p 10 (s03-head-contact "weight_q" issue)))))
  :hints (("Goal"
           :use (s03-the-released-embedding-wait-clock-uses-the-fetched-reference-token
                 (:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                            (pc 1) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-actual-embedding-weight-read-latches-the-trained-token-row-and-activation-lane
                            (prior (mv-nth 0 (s03-work-edge
                                             (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))
                            (pins wait-pin)
                            (token (ifix (nth pos (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock
                                                                               (acl2::stories260k-fixed-rom) sampled))))))
                            (ram (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                            (tape (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-a-loghead-ten-coefficient-has-exactly-the-required-width
                            (word (acl2::tp-read
                                     (list :rom :emb 0
                                           (ifix (nth pos (acl2::tp-get :tape
                                                            (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))))
                                           lane)
                                     (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))
                                     (acl2::stories260k-fixed-rom)
                                     (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance s03-the-embedding-weight-at-issue-is-the-physical-post-wait-register
                            (before-wait (mv-nth 0 (s03-work-edge
                                                   (s03-source-edge-environment prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-a-loghead-ten-coefficient-has-exactly-the-required-width
                                          (:e unsigned-byte-p) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
