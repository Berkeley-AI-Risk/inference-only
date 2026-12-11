(in-package "SV")
(include-book "source-pre-head-iterative-hold-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-hold-launches"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-iterative-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-all-the-ordinary-wait-gates-are-in-the-hold-gate-list
  (subsetp-equal *s03-wait-ordinary-enable-paths* *s03-parked-core-observed-gate-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e subsetp-equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-zero-hold-rom-gates-suppress-every-observed-rom-read
  (implies (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
    (equal (s260-rom-rows pre post) nil))
  :hints (("Goal"
           :use ((:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "weight_read")) (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "rotary_rom" . "CE")) (paths *s03-parked-core-observed-gate-paths*) (sample pre))
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" "exponential" . "request_valid_i"))
                            (paths *s03-parked-core-observed-gate-paths*) (sample pre)))
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane s260-core-pin
                                        (:e member-equal) (:e eql) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-ordering-no-hold-reads-keeps-the-empty-list
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles) :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-an-observed-write-list-containing-only-tape-writes-has-no-core-prefix
  (equal (take (- (len tape) (len tape)) tape) nil)
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-zero-hold-enables-and-no-new-launch-leave-only-the-service-tape-row
  (implies (and (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* pre)
                (equal (s260-issued-computation pre post) nil))
    (equal (s03-core-effect-observation pre post owner earlier-reads)
           (mv nil nil (s260-tape-row t pre post))))
  :hints (("Goal"
           :use (s03-all-the-ordinary-wait-gates-are-in-the-hold-gate-list
                 s03-the-zero-hold-rom-gates-suppress-every-observed-rom-read
                 (:instance s03-zero-observed-pins-hold-for-a-subset
                            (paths *s03-wait-ordinary-enable-paths*)
                            (all *s03-parked-core-observed-gate-paths*) (sample pre))
                 s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows)
           :in-theory (union-theories '(s03-core-effect-observation s260-effect-rows s260-issue-events
                                        s03-ordering-no-hold-reads-keeps-the-empty-list
                                        s03-an-observed-write-list-containing-only-tape-writes-has-no-core-prefix
                                        endp car-cons cdr-cons (:e equal) (:e zp) (:e binary-+) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-iterative-hold-gate-check-uses-the-observed-cursor-age
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (equal (s03-measured-paths *s03-hold-age-paths* pre) (list age)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (make-event
  (b* ((env '(s03-source-edge-environment prior pins (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post))))
    `(defthmd s03-a-saved-intermediate-iterative-cursor-disables-every-observed-core-work-gate
       (implies (and (natp pc) (< pc 98) (unsigned-byte-p 7 pos)
                     (natp age) (< 2 age) (< age 127)
                     (member-equal (car (s14-progress-decode pc pos)) '(9 11))
                     (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age i j k ell pos limit)))
         (s03-all-observed-pins-zero-p *s03-parked-core-observed-gate-paths* ,observed-pre))
       :hints (("Goal"
                :cases ((equal age 7))
                :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                                 (common (s260-source-configuration)))
                      (:instance s03-the-iterative-hold-gate-check-uses-the-observed-cursor-age (pre ,pre))
                      s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation
                      (:instance s03-the-observed-age-seven-iterative-clock-has-no-core-work-enables (env ,env))
                      (:instance s03-the-measured-intermediate-clocks-other-than-age-seven-have-no-work-enables (env ,env)))
                :in-theory (union-theories '(member-equal (:e equal) (:e nth))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(local (defthmd s03-an-iterative-hold-cursor-has-defined-pc-and-position
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (natp pc) (unsigned-byte-p 7 pos)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(nth true-listp len unsigned-byte-p integer-range-p natp
                                        car-cons cdr-cons (:e zp) (:e binary-+) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (cursor '(list 1 0 pc age i j k ell pos limit))
       (other '(if (equal engine :root) :divider :root)))
    `(defthmd s03-the-released-iterative-hold-clock-reads-writes-and-launches-no-core-work
       (implies (and (member-equal engine '(:root :divider)) (natp age) (<= 3 age) (< age 127)
                     (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
                     (< pc 98) (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                     (equal (car pins) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                     (s03-typed-idle-engine-p engine idle)
                     (s03-typed-idle-engine-p ,other (s03-iterative-engine-saved ,other prior))
                     (s03-iterative-slot-operand-domain-p engine x d)
                     (equal (s03-iterative-engine-saved engine prior)
                            (s03-iterative-slot-registers engine age x d idle)))
         (equal (s03-observed-core-edge prior pins owner earlier-reads)
                (mv (mv-nth 0 (s03-work-edge ,env)) nil nil
                    (s260-tape-row t ,observed-pre ,observed-post))))
       :hints (("Goal"
                :cases ((equal engine :root))
                :use (s03-an-iterative-hold-cursor-has-defined-pc-and-position
                      (:instance s03-the-released-iterative-hold-clock-does-not-report-a-new-engine-launch
                                 (common (s260-source-configuration)))
                      s03-a-saved-intermediate-iterative-cursor-disables-every-observed-core-work-gate
                      (:instance s03-zero-hold-enables-and-no-new-launch-leave-only-the-service-tape-row
                                 (pre ,observed-pre) (post ,observed-post)))
                :in-theory (union-theories '(s03-observed-core-edge s03-iterative-opcode
                                             mv-nth member-equal car-cons cdr-cons
                                             (:e equal) (:e <) (:e zp) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))

(local (defthmd s03-the-reference-iterative-hold-clock-has-no-core-events
  (implies (and (< 2 (nfix (acl2::tp-get :age sampled)))
                (not (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (equal (mv-nth 1 (acl2::ts-core-clock rom sampled)) nil))
  :hints (("Goal"
           :in-theory (enable acl2::s03-reference-clock-retires-instruction-p acl2::ts-core-clock)
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-iterative-hold-clock-matches-the-empty-reference-core-effect
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (other (if (equal engine :root) :divider :root))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (consp (acl2::tp-get :plan sampled))
                  (member-equal engine '(:root :divider)) (natp age) (<= 3 age) (< age 127)
                  (equal (car (s14-progress-decode pc pos)) (s03-iterative-opcode engine))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p engine idle)
                  (s03-typed-idle-engine-p other (s03-iterative-engine-saved other prior))
                  (s03-iterative-slot-operand-domain-p engine x d)
                  (equal (s03-iterative-engine-saved engine prior)
                         (s03-iterative-slot-registers engine age x d idle)))
      (equal (mv-nth 1 (s03-observed-core-edge prior pins owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled)))))
  :hints (("Goal"
           :cases ((equal engine :root))
           :use ((:instance s03-the-released-iterative-hold-clock-reads-writes-and-launches-no-core-work
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reference-iterative-hold-clock-has-no-core-events
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-iterative-opcode
                                        member-equal mv-nth natp nfix car-cons cdr-cons
                                        (:e equal) (:e <) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
