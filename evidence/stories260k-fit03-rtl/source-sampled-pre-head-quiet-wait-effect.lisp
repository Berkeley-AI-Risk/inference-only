(in-package "SV")
(include-book "source-pre-head-wait-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-idle-engines"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-engine-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-indexed-reference-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-wait-observer-with-disabled-rom-gates-has-no-rom-rows
  (implies (and (equal (s260-core-pin "weight_read" pre) 0)
                (equal (s260-pin '("core" "rotary_rom" . "CE") pre) 0)
                (equal (s260-pin '("core" "exponential" . "request_valid_i") pre) 0))
    (equal (s260-rom-rows pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane (:e eql) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-ordering-empty-wait-reads-preserves-the-empty-list
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles) :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-the-tape-only-write-list-has-an-empty-core-prefix
  (equal (take (- (len tape) (len tape)) tape) nil)
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-the-wait-observer-without-an-indexed-read-or-busy-engine-emits-no-core-effects
  (implies (and (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
                (equal (s260-rom-rows pre post) nil)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (mv-nth 0 (s03-core-effect-observation pre post owner earlier-reads)) nil))
  :hints (("Goal"
           :use (s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows
                 s03-disabled-core-issue-with-idle-iterative-post-ports-emits-no-arithmetic-issue
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "issue")) (paths *s03-wait-ordinary-enable-paths*) (sample pre)))
           :in-theory (union-theories '(s03-core-effect-observation s260-core-pin s260-effect-rows s260-issue-events
                                        s03-ordering-empty-wait-reads-preserves-the-empty-list
                                        s03-the-tape-only-write-list-has-an-empty-core-prefix
                                        mv-nth endp car-cons cdr-cons
                                        (:e equal) (:e member-equal) (:e zp) (:e binary-+) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (make-event
  (b* ((env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (cursor '(list 1 0 pc 1 i j k ell pos limit)))
    `(defthmd s03-the-released-age-one-clock-without-an-indexed-read-has-no-observed-core-effects
       (implies (and (s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
                     (< pc 98) (not (member-equal pc '(1 48 76)))
                     (equal (car pin) 1) (equal (s03-head-contact "cancel" ,pre) 0)
                     (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                     (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
         (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads)) nil))
       :hints (("Goal"
                :use ((:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                                 (common (s260-source-configuration)))
                      (:instance s03-the-released-pre-head-wait-clock-observes-a-weight-read-only-for-embedding
                                 (common (s260-source-configuration)))
                      (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                                 (age 1) (common (s260-source-configuration)))
                      (:instance s03-the-ordered-exponential-observer-reads-the-measured-request-and-index (env ,env))
                      (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                                 (path '("core" "rotary_rom" . "CE"))
                                 (paths *s03-wait-ordinary-enable-paths*) (sample ,observed-pre))
                      (:instance s03-a-released-pre-head-intake-clock-observes-no-busy-engine-before-or-after-the-edge
                                 (age 1) (common (s260-source-configuration)))
                      (:instance s03-the-wait-observer-with-disabled-rom-gates-has-no-rom-rows
                                 (pre ,observed-pre) (post ,observed-post))
                      (:instance s03-the-wait-observer-without-an-indexed-read-or-busy-engine-emits-no-core-effects
                                 (pre ,observed-pre) (post ,observed-post)))
                :expand ((s03-observed-core-edge prior pin owner earlier-reads))
                :in-theory (union-theories '(mv-nth member-equal car-cons cdr-cons
                                             (:e equal) (:e zp) (:e member-equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(local (defund s03-wait-lookup-and-destination-agree-with-the-reference-template-p (pc)
  (let ((template (nth pc *s14-pc-insns*)))
    (and (iff (member-equal (car template) '(:embed :lut)) (member-equal pc '(1 48 76)))
         (not (eq (caadr template) :logit))))))

(local (defun s03-reference-wait-template-table-checked-p (count)
  (if (zp count) t
    (and (s03-wait-lookup-and-destination-agree-with-the-reference-template-p (1- count))
         (s03-reference-wait-template-table-checked-p (1- count))))))

(local (defthmd s03-the-reference-wait-table-covers-each-pre-head-site
  (implies (and (natp pc) (< pc (nfix count)) (s03-reference-wait-template-table-checked-p count))
    (s03-wait-lookup-and-destination-agree-with-the-reference-template-p pc))
  :hints (("Goal"
           :induct (s03-reference-wait-template-table-checked-p count)
           :in-theory (e/d (s03-reference-wait-template-table-checked-p)
                           (s03-wait-lookup-and-destination-agree-with-the-reference-template-p))))))

(local (defthmd s03-a-pre-head-reference-wait-without-the-three-lookup-sites-has-no-indexed-read-or-logit-destination
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (implies (and (natp pc) (< pc 98) (not (member-equal pc '(1 48 76)))
                  (equal (car decoded) (nth pc *s14-pc-insns*)))
      (and (not (member-equal (car tx) '(:embed :lut))) (not (equal (car (caddr tx)) :logit)))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-wait-table-covers-each-pre-head-site (count 98)))
           :in-theory (union-theories '(s03-wait-lookup-and-destination-agree-with-the-reference-template-p
                                        acl2::s03-sampled-decoded-transaction acl2::tp-transaction acl2::tp-address
                                        car-cons cdr-cons (:e s03-reference-wait-template-table-checked-p)
                                        (:e nfix) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-reference-transaction-destination-is-its-third-field
  (equal (nth 2 tx) (caddr tx))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd stories260k-fit03-a-released-nonlookup-wait-clock-matches-the-empty-reference-core-effect
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98) (not (member-equal pc '(1 48 76)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-age-one-clock-without-an-indexed-read-has-no-observed-core-effects
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 1))
                 (:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (age 1))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree (age 1))
                 s03-a-pre-head-reference-wait-without-the-three-lookup-sites-has-no-indexed-read-or-logit-destination
                 (:instance acl2::s03-the-reference-clock-reports-the-ordered-effects-of-the-latched-pre-head-transaction
                            (acl2::rom rom) (acl2::engine sampled)))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                        s03-the-reference-transaction-destination-is-its-third-field
                                        member-eq (:e nfix) (:e zp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
