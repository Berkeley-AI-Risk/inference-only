(in-package "SV")
(include-book "source-pre-head-issue-memory-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-hold-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-ordering-an-empty-memory-read-list-at-issue-leaves-it-empty
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads)))))

(local (defthmd s03-discarding-the-service-tape-write-leaves-no-core-write-rows
  (equal (take (- (len tape) (len tape)) tape) nil)
  :hints (("Goal" :in-theory (enable take)))))

(local (defthmd s03-appending-no-effects-keeps-the-observed-issue-events
  (equal (append (s260-issue-events classes owner op args dst) nil)
         (s260-issue-events classes owner op args dst))
  :hints (("Goal" :induct (s260-issue-events classes owner op args dst)
           :in-theory (union-theories '(s260-issue-events binary-append endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-an-issue-observation-with-quiet-memory-ports-reports-only-its-observed-operation
  (b* ((pc (s260-core-pin "pc" pre))
       (code (s260-core-pin "op" pre))
       (op (and (natp code) (nth code *s14-operation-order*)))
       (roles (and (natp pc) (cadr (nth pc *s260-mux-roles*))))
       (classes (s260-issued-computation pre post))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) pre)))
       (args (and classes (s260-observed-args roles earlier-reads words op pre)))
       (dst (and classes (s260-source-issue-target pc pre))))
    (implies (s03-all-observed-pins-zero-p *s03-issue-memory-enable-paths* pre)
      (equal (s03-core-effect-observation pre post owner earlier-reads)
             (mv (s260-issue-events classes owner op args dst) nil (s260-tape-row t pre post)))))
  :hints (("Goal"
           :use (s03-the-issue-memory-enables-leave-only-the-service-tape-write-row)
           :in-theory (union-theories '(s03-core-effect-observation
                                        s03-ordering-an-empty-memory-read-list-at-issue-leaves-it-empty
                                        s03-discarding-the-service-tape-write-leaves-no-core-write-rows
                                        s03-appending-no-effects-keeps-the-observed-issue-events
                                        s260-effect-rows binary-append car-cons cdr-cons endp
                                        (:e equal) (:e endp) (:e cons))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-physical-pre-head-issue-core-record-contains-only-the-observed-operation
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (measured-pc (s260-core-pin "pc" observed-pre))
       (code (s260-core-pin "op" observed-pre))
       (op (and (natp code) (nth code *s14-operation-order*)))
       (roles (and (natp measured-pc) (cadr (nth measured-pc *s260-mux-roles*))))
       (classes (s260-issued-computation observed-pre observed-post))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) observed-pre)))
       (args (and classes (s260-observed-args roles earlier-reads words op observed-pre)))
       (dst (and classes (s260-source-issue-target measured-pc observed-pre))))
    (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 2 i j k ell pos limit))
      (equal (s03-observed-core-edge prior pin owner earlier-reads)
             (mv next (s260-issue-events classes owner op args dst) nil (s260-tape-row t observed-pre observed-post)))))
  :hints (("Goal"
           :use ((:instance s03-the-saved-issue-cursor-measures-no-memory-enables-in-the-core-observer
                            (common (s260-source-configuration)))
                 (:instance s03-an-issue-observation-with-quiet-memory-ports-reports-only-its-observed-operation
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
                        (union-theories '(s03-observed-core-edge (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
