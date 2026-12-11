(in-package "SV")
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-issue-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-issue-opcode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-issue-destination"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-issue-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-reported-issue-requires-a-nonempty-engine-observation
  (implies (consp (s260-issue-events classes owner op args dst))
    (consp classes))
  :hints (("Goal" :expand ((s260-issue-events classes owner op args dst))
           :in-theory (union-theories '(endp atom (:e consp)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-issue-events-are-parametric-in-arguments-and-destination
  (implies (equal (s260-issue-events classes owner op nil nil)
                  (list (list :issue owner op nil nil)))
    (equal (s260-issue-events classes owner op args dst)
           (list (list :issue owner op args dst))))
  :hints (("Goal" :cases ((consp classes) (consp (cdr classes)))
           :expand ((s260-issue-events classes owner op nil nil)
                    (s260-issue-events classes owner op args dst)
                    (s260-issue-events (cdr classes) owner op nil nil)
                    (s260-issue-events (cdr classes) owner op args dst))
           :in-theory (union-theories '(endp atom cons-equal car-cons cdr-cons (:e consp)
                                        (:e equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

; The engine observation and the operand history are separate inputs to
; this composition. The saved PC, opcode and destination come from the
; actual issue edge.
(defthmd s03-the-observed-pre-head-issue-record-matches-the-sampled-reference-instruction
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (owner (acl2::tp-get :owner sampled))
       (op (car tx))
       (args (cadr tx))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (words (take (s260-operation-arity op) (s260-port-values (s260-operand-outputs) observed-pre)))
       (classes (s260-issued-computation observed-pre observed-post)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s260-issue-events classes owner op nil nil)
                         (list (list :issue owner op nil nil)))
                  (s03-operand-roles-read-their-numbered-reference-arguments-p roles args earlier-reads)
                  (s03-issued-word-matches-each-reference-argument-p args words op observed-pre))
      (and (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
                  (mv-nth 1 (acl2::ts-core-clock rom sampled)))
           (equal (mv-nth 2 (s03-observed-core-edge prior pin owner earlier-reads)) nil))))
  :hints (("Goal"
           :use ((:instance s03-the-released-pre-head-issue-observer-decodes-the-current-sampled-reference-opcode
                            (age 2))
                 (:instance s03-the-observed-pre-head-destination-is-the-exact-decoded-sampled-reference-destination
                            (age 2))
                 (:instance s03-the-physical-pre-head-issue-core-record-contains-only-the-observed-operation
                            (owner (acl2::tp-get :owner sampled)))
                 s03-the-aligned-sampled-reference-issue-clock-reports-the-exact-ordered-instruction
                 (:instance s03-a-reported-issue-requires-a-nonempty-engine-observation
                            (owner (acl2::tp-get :owner sampled))
                            (op (car (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (args nil) (dst nil)
                            (classes (s260-issued-computation
                                       (mv-nth 0 (s03-core-effect-probe-pair
                                         (s03-source-edge-environment prior pin (s260-source-configuration))
                                         (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                    prior pin (s260-source-configuration))))
                                         (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                    prior pin (s260-source-configuration))))))
                                       (mv-nth 1 (s03-core-effect-probe-pair
                                         (s03-source-edge-environment prior pin (s260-source-configuration))
                                         (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                    prior pin (s260-source-configuration))))
                                         (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                    prior pin (s260-source-configuration)))))))))
                 (:instance s03-constant-role-addresses-and-exact-issued-words-determine-the-complete-ordered-argument-list
                            (roles (cadr (nth pc *s260-mux-roles*)))
                            (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (words (take (s260-operation-arity (car (acl2::s03-sampled-decoded-transaction rom sampled)))
                                         (s260-port-values (s260-operand-outputs)
                                           (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))))
                            (op (car (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p s03-issue-events-are-parametric-in-arguments-and-destination
                                          car-cons cdr-cons (:e equal) (:e consp) (:e nth))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
