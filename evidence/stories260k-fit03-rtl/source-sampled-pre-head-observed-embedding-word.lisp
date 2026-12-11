(in-package "SV")
(include-book "source-pre-head-observed-embedding-weight"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-embedding-wait-token"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-work-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-reading-the-final-reference-argument-reports-its-word
  (implies (equal (acl2::tp-reads (last args) owner) (list (list :read owner key value)))
    (equal (cadar (last args)) value))
  :hints (("Goal" :induct (last args)
           :in-theory (union-theories '(last acl2::tp-reads endp atom car-cons cdr-cons cons-equal
                                        (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-six-bit-embedding-lanes-are-valid-reference-indices
  (implies (unsigned-byte-p 6 lane) (natp lane))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-released-embedding-fetch-matches-both-wait-states
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched pre &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (cursor (list 1 0 1 1 lane 0 0 0 pos limit)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor fetched) cursor)
           (unsigned-byte-p 6 lane) (natp lane)
           (s03-sampled-pre-head-memory-matches-p fetched rom sampled-next greedy-next tail (car cache) (cadr cache) marks)
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :tape sampled-next) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (s03-six-bit-embedding-lanes-are-valid-reference-indices
                 (:instance stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
                            (pin fetch-pin) (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0)
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 0) (pc 1) (pins fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::marks marks)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p s03-embedding-cursor-successor cons-equal car-cons cdr-cons
                                          (:e member-equal) (:e unsigned-byte-p) (:e natp) (:e zp)
                                          (:e equal) (:e <) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-sampled-embedding-argument-ends-with-the-wait-clock-coefficient
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 1 1 lane 0 0 0 pos limit))
       (tape (acl2::tp-get :tape sampled))
       (key (list :rom :emb 0 (ifix (nth pos tape)) lane))
       (word (acl2::tp-read key (acl2::tp-get :ram sampled) rom tape))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pos) (natp lane)
                  (acl2::m5dp-token-list-p tape))
      (equal (cadar (last args)) word)))
  :hints (("Goal"
           :use ((:instance s03-the-sampled-reference-embedding-wait-clock-reads-the-coefficient-for-the-exact-tape-token
                            (i lane))
                 (:instance s03-the-aligned-sampled-reference-wait-clock-reports-the-indexed-rom-read
                            (rom (acl2::stories260k-fixed-rom)) (pc 1) (i lane) (j 0) (k 0) (ell 0))
                 (:instance s03-reading-the-final-reference-argument-reports-its-word
                            (args (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (owner (acl2::tp-get :owner sampled))
                            (key (list :rom :emb 0 (ifix (nth pos (acl2::tp-get :tape sampled))) lane))
                            (value (acl2::tp-read
                                     (list :rom :emb 0 (ifix (nth pos (acl2::tp-get :tape sampled))) lane)
                                     (acl2::tp-get :ram sampled) (acl2::stories260k-fixed-rom)
                                     (acl2::tp-get :tape sampled)))))
           :in-theory (set-difference-theories
                        (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-observed-embedding-coefficient-is-the-final-sampled-reference-issue-word
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (issue-env (s03-source-edge-environment waited issue-pin common))
       ((mv & issue post) (s03-work-edge issue-env))
       ((mv observed-pre &) (s03-core-effect-probe-pair issue-env issue post))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pos)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (equal (s260-pin-word (s260-core-pin "weight_q" observed-pre) 10 t) (cadar (last args)))))
  :hints (("Goal"
           :use (s03-the-released-embedding-fetch-matches-both-wait-states
                 s03-the-released-embedding-wait-clock-uses-the-fetched-reference-token
                 (:instance s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
                            (pc 1) (common (s260-source-configuration)))
                 (:instance s03-the-sampled-embedding-argument-ends-with-the-wait-clock-coefficient
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))))
                 (:instance s03-the-observed-embedding-issue-word-is-the-coefficient-from-the-actual-wait-clock
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                             prior fetch-pin (s260-source-configuration)))))
                            (ram (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                            (tape (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))
                            (token (ifix (nth pos (acl2::tp-get :tape
                                          (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled))))))))
           :in-theory (set-difference-theories
                        (union-theories '((:e equal) (:e unsigned-byte-p) car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
