(in-package "SV")
(include-book "source-pre-head-wait-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-wait-observer-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-engine-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-ordering-with-no-observed-reads-keeps-no-rows
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-ordering-a-singleton-observed-read-keeps-that-row
  (equal (s260-reorder-source-reads roles (list row)) (list row))
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads
                              s03-ordering-with-no-observed-reads-keeps-no-rows
                              assoc-equal remove1-equal)
           :do-not '(generalize fertilize)))))

(local (defthmd s03-ordering-the-only-observed-read-keeps-that-row
  (implies (and (true-listp rows) (<= (len rows) 1))
    (equal (s260-reorder-source-reads roles rows) rows))
  :hints (("Goal" :cases ((consp rows))
           :use (s03-ordering-with-no-observed-reads-keeps-no-rows
                 (:instance s03-ordering-a-singleton-observed-read-keeps-that-row
                            (row (car rows))))
           :in-theory (disable s260-reorder-source-reads)
           :do-not-induct t))))

(local (defthmd s03-subtracting-the-service-tape-rows-from-the-observed-writes-leaves-no-rows
  (equal (take (- (len tape) (len tape)) tape) nil)
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-appending-no-effects-keeps-the-observed-read-effects
  (equal (append (s260-effect-rows :read owner rows) nil)
         (s260-effect-rows :read owner rows))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(s260-effect-rows binary-append len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-wait-observer-with-idle-engines-emits-only-its-rom-rows
  (let ((rows (s260-rom-rows pre post)))
    (implies (and (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* pre)
                  (true-listp rows) (<= (len rows) 1)
                  (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                  (equal (s260-pin '("core" "root" . "busy_q") post) 0))
      (equal (s03-core-effect-observation pre post owner earlier-reads)
             (mv (s260-effect-rows :read owner rows) rows (s260-tape-row t pre post)))))
  :hints (("Goal"
           :use (s03-the-ordinary-wait-gates-leave-only-the-rom-read-and-service-tape-write-rows
                 s03-disabled-core-issue-with-idle-iterative-post-ports-emits-no-arithmetic-issue
                 (:instance s03-a-zero-observed-pin-is-zero-at-every-listed-path
                            (path '("core" . "issue")) (paths *s03-wait-ordinary-enable-paths*) (sample pre)))
           :in-theory (union-theories '(s03-core-effect-observation s260-core-pin
                                        s03-ordering-the-only-observed-read-keeps-that-row
                                        s03-subtracting-the-service-tape-rows-from-the-observed-writes-leaves-no-rows
                                        s03-appending-no-effects-keeps-the-observed-read-effects
                                        s260-effect-rows s260-issue-events binary-append car-cons cdr-cons endp
                                        (:e equal) (:e member-equal) (:e endp) (:e cons))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-noniterative-wait-clock-emits-only-the-indexed-rom-read
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 1 i j k ell pos limit))
       (rows (s260-rom-rows observed-pre observed-post)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (equal (s03-observed-core-edge prior pin owner earlier-reads)
             (mv next (s260-effect-rows :read owner (last rows)) rows (s260-tape-row t observed-pre observed-post)))))
  :hints (("Goal"
           :use ((:instance s03-the-released-pre-head-wait-observer-selects-at-most-one-rom-read
                            (common (s260-source-configuration)))
                 (:instance s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
                            (age 1) (common (s260-source-configuration)))
                 (:instance s03-the-wait-observer-with-idle-engines-emits-only-its-rom-rows
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                       prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                       prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin (s260-source-configuration))
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-observed-core-edge (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
