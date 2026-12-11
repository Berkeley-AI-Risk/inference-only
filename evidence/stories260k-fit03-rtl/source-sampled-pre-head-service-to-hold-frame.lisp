(in-package "SV")
(include-book "source-sampled-pre-head-issue-state-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-actual-source-observer-state-is-the-work-edge-successor
  (equal (mv-nth 0 (s03-observe-sampled-source-edge prior pin edge ghost))
         (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (pins pin)))
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))))))

(local (defthm s03-an-actual-work-and-reference-edge-updates-the-eight-hold-frame-fields
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre &) (s03-work-edge env))
       ((mv & & next-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv next-sampled & &) (acl2::ts-cycle pin edge rom sampled))
       ((mv next-greedy & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (next-tx-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                           (s03-reference-transmit-word (s03-transmit-command pre)))))
    (equal (s03-sampled-hold-frame-step pin (list prior edge ghost sampled greedy shadow dirty tx-cursor))
           (list next (1+ (nfix edge)) next-ghost next-sampled next-greedy
                 (car cache) (cadr cache) next-tx-cursor)))
  :hints (("Goal"
           :use (s03-the-actual-source-observer-state-is-the-work-edge-successor)
           :in-theory (union-theories '(s03-sampled-hold-frame-step s03-trained-work-edge car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-a-natural-pin-edge-count-does-not-need-normalization
  (implies (natp edge) (equal (nfix edge) edge))))

(local (defthmd s03-the-first-three-service-edge-numbers-are-natural-offsets
  (implies (natp edge)
    (and (natp (1+ edge)) (natp (+ 2 edge))
         (equal (1+ (1+ edge)) (+ 2 edge))
         (equal (1+ (+ 2 edge)) (+ 3 edge))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (issued `(mv-nth 0 (s03-work-edge ,issue-env)))
       (first '(s03-observe-sampled-source-edge prior fetch-pin edge ghost))
       (fetch-ghost `(mv-nth 2 ,first))
       (second `(s03-observe-sampled-source-edge ,fetched wait-pin (1+ edge) ,fetch-ghost))
       (wait-ghost `(mv-nth 2 ,second))
       (third `(s03-observe-sampled-source-edge ,waited issue-pin (+ 2 edge) ,wait-ghost))
       (ref-first `(acl2::ts-cycle fetch-pin edge ,rom sampled))
       (ref-fetch `(mv-nth 0 ,ref-first))
       (ref-second `(acl2::ts-cycle wait-pin (1+ edge) ,rom ,ref-fetch))
       (ref-wait `(mv-nth 0 ,ref-second))
       (ref-third `(acl2::ts-cycle issue-pin (+ 2 edge) ,rom ,ref-wait))
       (ref-issue `(mv-nth 0 ,ref-third))
       (greedy-fetch `(mv-nth 0 (acl2::tp-engine ,rom greedy)))
       (greedy-wait `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-fetch)))
       (cache-fetch `(acl2::m5d-cache-shadow-step ,rom greedy shadow dirty))
       (cache-wait `(acl2::m5d-cache-shadow-step ,rom ,greedy-fetch (car ,cache-fetch) (cadr ,cache-fetch)))
       (fetch-header `(mv-nth 1 (s03-configured-source-edge prior fetch-pin ,common)))
       (wait-header `(mv-nth 1 (s03-configured-source-edge ,fetched wait-pin ,common)))
       (issue-header `(mv-nth 1 (s03-configured-source-edge ,waited issue-pin ,common)))
       (next-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                            (s03-reference-transmit-word (s03-transmit-command ,fetch))))
       (issue-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,fetched) ,next-tx-cursor
                                             (s03-reference-transmit-word (s03-transmit-command ,wait))))
       (after-issue-tx-cursor `(s14-uart-ghost-next (s03-saved-transmitter ,waited) ,issue-tx-cursor
                                                   (s03-reference-transmit-word (s03-transmit-command ,issue))))
       (code '(car (s14-progress-decode pc pos)))
       (engine `(if (equal ,code 11) :root :divider))
       (idle `(s03-iterative-engine-saved ,engine prior))
       (greedy-issue `(mv-nth 0 (acl2::tp-engine ,rom ,greedy-wait)))
       (cache-issue `(acl2::m5d-cache-shadow-step ,rom ,greedy-wait (car ,cache-wait) (cadr ,cache-wait)))
       (issue-after '(list 1 0 pc 3 i j k ell pos limit))
       (ref-fetch-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,first) ,ref-fetch
                                                           (mv-nth 1 ,ref-first) (mv-nth 2 ,ref-first)))
       (ref-wait-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,second) ,ref-wait
                                                          (mv-nth 1 ,ref-second) (mv-nth 2 ,ref-second)))
       (ref-issue-clock `(s03-sampled-clock-record-agrees-p ,rom (mv-nth 1 ,third) ,ref-issue
                                                           (mv-nth 1 ,ref-third) (mv-nth 2 ,ref-third)))
       (prefix
        `((s03-released-direct-fetch-state-p prior fetch-pin sampled greedy tail shadow dirty marks
                                             pc i j k ell pos limit)
          (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s03-typed-sampler-registers-p (s03-service-sampler-state prior))
          (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
          (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior))
          (equal (car ghost) (acl2::tp-get :owner sampled))
          (not (acl2::tp-get :tx sampled)) (not (acl2::s03-sampled-reference-receives-clear-p sampled))
          (s14-rxp (s03-receiver-state prior))
          (equal (s14-rx-decode (s03-receiver-state prior)) (acl2::tp-get :rx sampled))
          (s03-physical-packet-header-state-p ,fetch-header (acl2::tp-get :partial sampled) fetch-physical-wait
            (len (acl2::tp-get :tape sampled)) 1 0 0 fetch-winner)
          (implies (equal (cadr (acl2::tp-get :partial sampled)) 3)
            (equal fetch-physical-wait (acl2::tp-get :wait sampled)))
          (s03-saved-transmit-state-matches-reference-p prior tx-cursor nil)
          (equal (car wait-pin) 1) (bitp (cadr wait-pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,ref-fetch))
          (s03-physical-packet-header-state-p ,wait-header (acl2::tp-get :partial ,ref-fetch) wait-physical-wait
            (len (acl2::tp-get :tape ,ref-fetch)) 1 0 0 wait-winner)
          (implies (equal (cadr (acl2::tp-get :partial ,ref-fetch)) 3)
            (equal wait-physical-wait (acl2::tp-get :wait ,ref-fetch)))))
       (issue-boundary
        `((equal (car issue-pin) 1) (bitp (cadr issue-pin))
          (not (acl2::s03-sampled-reference-receives-clear-p ,ref-wait))
          (s03-physical-packet-header-state-p ,issue-header (acl2::tp-get :partial ,ref-wait) issue-physical-wait
            (len (acl2::tp-get :tape ,ref-wait)) 1 0 0 issue-winner)
          (implies (equal (cadr (acl2::tp-get :partial ,ref-wait)) 3)
            (equal issue-physical-wait (acl2::tp-get :wait ,ref-wait)))))
       (pins '(list fetch-pin wait-pin issue-pin))
       (initial '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (frame `(s03-sampled-hold-frame-after-pins ,pins ,initial))
       (physical-frame `(list ,issued (+ 3 edge) (mv-nth 2 ,third) ,ref-issue ,greedy-issue
                         (car ,cache-issue) (cadr ,cache-issue) ,after-issue-tx-cursor))
       (next-frame `(s03-matched-sampled-hold-frame-p ,frame ,issue-after tail marks ,idle))
       (normalized-frame `(s03-matched-sampled-hold-frame-p ,physical-frame ,issue-after tail marks ,idle))
       (preconditions
        `(,@prefix ,@issue-boundary
          (implies (member-equal pc '(48 76)) (s03-exponential-response-safe-p ,fetch)))))
    `(progn
       (local (defthmd s03-the-threaded-frame-after-three-pins-is-the-actual-issue-successor
         (implies (natp edge) (equal ,frame ,physical-frame))
         :hints (("Goal"
                  :use (s03-the-first-three-service-edge-numbers-are-natural-offsets)
                  :in-theory (union-theories '(s03-sampled-hold-frame-after-pins
                                               s03-an-actual-work-and-reference-edge-updates-the-eight-hold-frame-fields
                                               s03-a-natural-pin-edge-count-does-not-need-normalization
                                               car-cons cdr-cons endp (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-three-individual-service-records-make-the-matched-three-pin-prefix
         (implies (and (natp edge) ,ref-fetch-clock ,ref-wait-clock ,ref-issue-clock)
           (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled))
         :hints (("Goal"
                  :use ((:instance s03-the-actual-source-observer-state-is-the-work-edge-successor (pin fetch-pin))
                        (:instance s03-the-actual-source-observer-state-is-the-work-edge-successor
                                   (prior ,fetched) (pin wait-pin) (edge (1+ edge)) (ghost ,fetch-ghost))
                        s03-the-first-three-service-edge-numbers-are-natural-offsets)
                  :in-theory (union-theories '(s03-source-and-reference-clocks-agree-p
                                               s03-a-natural-pin-edge-count-does-not-need-normalization
                                               car-cons cdr-cons endp (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-related-issue-successor-satisfies-the-matched-hold-frame
         (implies (and ,@preconditions)
           ,normalized-frame)
         :hints (("Goal"
                  :use (stories260k-fit03-the-three-released-intake-and-issue-clocks-match-and-establish-the-hold-state)
                  :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-released-direct-fetch-state-p
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-three-intake-and-issue-pins-start-the-exact-matched-hold-frame
         (implies (and (natp edge) ,@preconditions)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                ,next-frame))
         :hints (("Goal"
                  :use (s03-the-threaded-frame-after-three-pins-is-the-actual-issue-successor
                        s03-three-individual-service-records-make-the-matched-three-pin-prefix
                        s03-the-related-issue-successor-satisfies-the-matched-hold-frame
                        stories260k-fit03-the-three-released-intake-and-issue-clocks-match-and-establish-the-hold-state)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
