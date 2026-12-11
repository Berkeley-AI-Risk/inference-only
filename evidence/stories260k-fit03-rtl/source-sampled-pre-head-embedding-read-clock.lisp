(in-package "SV")
(include-book "source-sampled-pre-head-embedding-wait-token"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-weight-observed-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-defined-weight-row-is-the-only-effect-of-a-single-rom-read
  (implies (and (true-listp rows) (<= (len rows) 1)
                (equal (car rows) (list :weights key value)))
    (equal (s260-effect-rows :read owner rows) (list (list :read owner key value))))
  :hints (("Goal"
           :in-theory (enable s260-effect-rows true-listp len)
           :do-not-induct t))))

(local (defthmd s03-an-embedding-token-and-lane-are-legal-trained-weight-coordinates
  (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane))
    (and (s03-trained-weight-coordinate-p :emb 0 token lane)
         (unsigned-byte-p 10 lane)))
  :hints (("Goal"
           :in-theory (enable s03-trained-weight-coordinate-p unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-released-embedding-wait-observer-reads-its-one-measured-token-coefficient
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (rows (s260-rom-rows observed-pre observed-post))
       (cursor (list 1 0 1 1 lane 0 0 0 pos limit))
       (key (list :rom :emb 0 token lane))
       (word (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (equal (s03-head-contact "token_operand" pre) token))
      (equal (s260-effect-rows :read owner rows) (list (list :read owner key word)))))
  :hints (("Goal"
           :use (s03-an-embedding-token-and-lane-are-legal-trained-weight-coordinates
                 (:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                            (pc 1) (i lane) (j 0) (k 0) (ell 0) (common (s260-source-configuration)))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (pc 1) (age 1) (i lane) (j 0) (k 0) (ell 0) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (pc 1) (age 1) (live 1)
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-first-observed-rom-row-is-the-trained-word-for-the-measured-weight-fetch
                            (pc 1) (column 0) (ell 0) (k 0) (pins pin)
                            (arg0 (s03-head-contact "arg0"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                              prior pin (s260-source-configuration))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-a-defined-weight-row-is-the-only-effect-of-a-single-rom-read
                                          s03-pre-head-trained-weight-key member-equal
                                          nth car-cons cdr-cons (:e unsigned-byte-p) (:e bitp) (:e equal) (:e <) (:e zp) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-an-embedding-lane-that-fits-the-physical-index-is-natural
  (implies (unsigned-byte-p 6 lane) (natp lane))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthmd s03-the-physical-embedding-wait-rom-read-is-the-corresponding-sampled-reference-effect
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       (wait-env (s03-source-edge-environment fetched wait-pin common))
       ((mv & wait response) (s03-work-edge wait-env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair wait-env wait response))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (owner (acl2::tp-get :owner sampled-next)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pos)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (equal (s260-effect-rows :read owner (s260-rom-rows observed-pre observed-post))
             (mv-nth 1 (acl2::ts-core-clock rom sampled-next)))))
  :hints (("Goal"
           :use (s03-an-embedding-lane-that-fits-the-physical-index-is-natural
                 (:instance stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
                            (pin fetch-pin) (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0)
                            (rom (acl2::stories260k-fixed-rom)))
                 s03-the-released-embedding-wait-clock-uses-the-fetched-reference-token
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::marks marks))
                 (:instance s03-the-sampled-reference-embedding-wait-clock-reads-the-coefficient-for-the-exact-tape-token
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))
                            (i lane)
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))))
                 (:instance s03-the-released-embedding-wait-observer-reads-its-one-measured-token-coefficient
                            (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))
                            (ram (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock
                                              (acl2::stories260k-fixed-rom) sampled))))
                            (tape (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock
                                              (acl2::stories260k-fixed-rom) sampled))))
                            (owner (acl2::tp-get :owner (mv-nth 0 (acl2::ts-core-clock
                                              (acl2::stories260k-fixed-rom) sampled))))
                            (token (ifix (nth pos (acl2::tp-get :tape (mv-nth 0
                                             (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                          member-equal (:e equal) (:e natp) (:e <) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
