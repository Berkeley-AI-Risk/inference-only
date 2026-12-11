(in-package "SV")
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-release"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-slot-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-sampled-arithmetic-frame-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-the-fast-retirement-successor-edge-number-is-natural
  (natp (1+ (nfix edge)))))

(local (make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (prior '(car frame))
       (edge '(cadr frame))
       (ref '(cadddr frame))
       (pre `(mv-nth 1 (s03-configured-source-edge ,prior pin ,common)))
       (work-pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,prior pin ,common))))
       (wait `(s260-pin "wait_clocks" ,pre))
       (partial `(acl2::tp-get :partial ,ref)))
    `(defthmd s03-a-related-age-seven-fast-frame-supplies-the-released-header-and-command-successor
       (implies (and (s03-matched-sampled-hold-frame-p frame (list 1 0 pc 7 i j k ell pos limit) tail marks idle)
                     (s03-working-hold-command-frame-p frame)
                     (equal (car pin) 1) (bitp (cadr pin))
                     (not (acl2::s03-sampled-reference-receives-clear-p ,ref)))
         (and (s03-physical-packet-header-state-p ,pre ,partial ,wait (len (acl2::tp-get :tape ,ref)) 1 0 0 0)
              (implies (equal (cadr ,partial) 3) (equal ,wait (acl2::tp-get :wait ,ref)))
              (equal (s03-head-contact "cancel" ,work-pre) 0)
              (s03-working-hold-command-frame-p (s03-sampled-hold-frame-step pin frame))))
       :hints (("Goal"
                :use ((:instance stories260k-fit03-an-uncancelled-working-pin-preserves-the-complete-saved-command-state-and-parser
                                 (prior ,prior) (edge ,edge) (sampled ,ref) (age 7)
                                 (tx-cursor (cadddr (cddddr frame))))
                      s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                 (prior ,prior) (pins pin) (common ,common))
                      (:instance acl2::s03-a-released-working-service-clock-preserves-the-parsed-prefix-deadline-and-cached-length
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::state ,ref))
                      (:instance acl2::s03-an-uncancelled-active-service-clock-keeps-the-request-owner-tape-seed-and-rng
                                 (acl2::pins pin) (acl2::edge ,edge) (acl2::rom ,rom) (acl2::s ,ref) (acl2::field :tape)))
                :in-theory (union-theories '(s03-matched-sampled-hold-frame-p s03-working-hold-command-frame-p
                                             s03-trained-work-edge s03-the-fast-retirement-successor-edge-number-is-natural
                                             car-cons cdr-cons (:e equal) (:e <) (:e member-equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(defthmd s03-the-first-three-threaded-clock-states-are-the-exact-work-clock-successors
  (b* ((common (s260-source-configuration))
       ((list src) frame)
       ((mv fetched & &) (s03-work-edge (s03-source-edge-environment src fetch-pin common)))
       ((mv waited & &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv issued & &) (s03-work-edge (s03-source-edge-environment waited issue-pin common))))
    (equal (car (s03-sampled-hold-frame-after-pins (list fetch-pin wait-pin issue-pin) frame)) issued))
  :hints (("Goal"
           :use ((:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                            (pins (list fetch-pin wait-pin issue-pin)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (car frame)) (pins fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (mv-nth 0 (s03-configured-source-edge (car frame) fetch-pin (s260-source-configuration))))
                            (pins wait-pin) (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (prior (mv-nth 0 (s03-configured-source-edge
                                     (mv-nth 0 (s03-configured-source-edge (car frame) fetch-pin (s260-source-configuration)))
                                     wait-pin (s260-source-configuration))))
                            (pins issue-pin) (common (s260-source-configuration))))
           :expand ((s03-service-state-after-pins (list fetch-pin wait-pin issue-pin) (car frame) (s260-source-configuration))
                    (:free (source) (s03-service-state-after-pins (list wait-pin issue-pin) source (s260-source-configuration)))
                    (:free (source) (s03-service-state-after-pins (list issue-pin) source (s260-source-configuration)))
                    (:free (source) (s03-service-state-after-pins nil source (s260-source-configuration))))
           :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (frame '(list prior edge ghost sampled greedy shadow dirty tx-cursor))
       (start '(list 1 0 pc 0 i j k ell pos limit))
       (terminal '(list 1 0 pc 7 i j k ell pos limit))
       (intake '(list fetch-pin wait-pin issue-pin))
       (pins `(append ,intake hold-pins))
       (after-intake `(s03-sampled-hold-frame-after-pins ,intake ,frame))
       (boundary `(s03-sampled-hold-frame-after-pins ,pins ,frame))
       (idle '(s03-iterative-engine-saved (if (equal (car (s14-progress-decode pc pos)) 11) :root :divider) prior))
       (ref `(cadddr ,boundary))
       (saved `(car ,boundary))
       (after `(s03-sampled-hold-frame-step retire-pin ,boundary))
       (pre `(mv-nth 1 (s03-configured-source-edge ,saved retire-pin ,common)))
       (work-pre `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,saved retire-pin ,common))))
       (number `(s260-pin "wait_clocks" ,pre))
       (partial `(acl2::tp-get :partial ,ref))
       (base `((s03-matched-pre-issue-intake-frame-p ,frame ,start tail marks)
               (s03-working-hold-command-frame-p ,frame)
               (s03-saved-exponential-response-is-safe-p prior)
               (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
               (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
               (equal (len hold-pins) 4) (acl2::tp-pins-p ,pins)
               (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p ,pins edge ,rom sampled)))
       (retire-release `((equal (car retire-pin) 1) (bitp (cadr retire-pin))
                         (not (acl2::s03-sampled-reference-receives-clear-p ,ref)))))
    `(progn
       (defthmd s03-seven-released-related-fast-clocks-reach-the-actual-terminal-arithmetic-state
         (implies (and ,@base)
           (and (s03-source-and-reference-clocks-agree-p ,pins prior edge ghost ,rom sampled)
                (s03-working-hold-command-frame-p ,boundary)
                (s03-matched-sampled-hold-frame-p ,boundary ,terminal tail marks ,idle)
                (s03-released-uncancelled-core-pin-prefix-p hold-pins (car ,after-intake) ,common)
                (equal (cadr ,boundary) (+ 7 edge))
                (equal ,saved (s03-service-state-after-pins hold-pins (car ,after-intake) ,common))
                (equal ,ref (acl2::s03-sampled-reference-after-pins ,pins edge ,rom sampled))))
         :hints (("Goal"
                  :use (stories260k-fit03-a-related-instruction-matches-every-released-clock-from-intake-to-the-retirement-boundary
                        (:instance s03-the-threaded-arithmetic-prefix-counts-the-actual-number-of-clocks
                                   (frame ,frame) (pins ,pins))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (frame ,after-intake) (pins hold-pins))
                        (:instance s03-the-released-hold-frame-finishes-at-the-configured-rtl-and-sampled-service-states
                                   (frame ,frame) (pins ,pins))
                        (:instance s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                   (frame ,frame) (prefix ,intake) (suffix hold-pins)))
                  :in-theory (union-theories '(s03-working-hold-command-frame-p binary-append len endp car-cons cdr-cons
                                               (:e binary-+) (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t)))
       (defthmd s03-the-related-fast-retirement-pin-derives-its-physical-header-and-command-successor
         (implies (and ,@base ,@retire-release)
           (and (s03-physical-packet-header-state-p ,pre ,partial ,number (len (acl2::tp-get :tape ,ref)) 1 0 0 0)
                (implies (equal (cadr ,partial) 3) (equal ,number (acl2::tp-get :wait ,ref)))
                (equal (s03-head-contact "cancel" ,work-pre) 0)
                (s03-working-hold-command-frame-p ,after)))
         :hints (("Goal"
                  :use (s03-seven-released-related-fast-clocks-reach-the-actual-terminal-arithmetic-state
                        (:instance s03-a-related-age-seven-fast-frame-supplies-the-released-header-and-command-successor
                                   (frame ,boundary) (pin retire-pin) (idle ,idle)))
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
