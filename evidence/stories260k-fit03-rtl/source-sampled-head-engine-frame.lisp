(in-package "SV")
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-idle-engine"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-the-live-saved-head-cursor-is-its-six-physical-coordinates
  (implies (s03-head-live-cursor-p cursor)
    (and (equal cursor (list 1 (cadr cursor) (nth 2 cursor) (nth 3 cursor) (nth 4 cursor) 0))
         (or (equal (cadr cursor) 98) (equal (cadr cursor) 99))))
  :hints (("Goal" :in-theory (enable s03-head-live-cursor-p len true-listp nth)))
  :rule-classes nil))

(defthmd s03-a-released-live-head-clock-exposes-its-exact-clear-or-tied-mac-opcode
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior)))
    (implies (and (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (s03-head-contact "op" pre) (if (equal (cadr cursor) 98) 0 6))))
  :hints (("Goal"
           :use (stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                 s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
                 (:instance s03-the-live-saved-head-cursor-is-its-six-physical-coordinates
                            (cursor (s03-head-saved-cursor prior)))
                 (:instance s03-released-head-contacts-use-the-two-fixed-decodes
                            (env (s03-source-edge-environment prior pins common))
                            (pc (cadr (s03-head-saved-cursor prior)))
                            (age (nth 2 (s03-head-saved-cursor prior)))
                            (row (nth 3 (s03-head-saved-cursor prior)))
                            (column (nth 4 (s03-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-released-head-state-p s03-head-reset-released-and-not-cancelled-p
                                        s03-measured-paths s03-head-contact car-cons cdr-cons cons-equal
                                        (:e endp) (:e svar) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd stories260k-fit03-each-released-head-clock-frames-the-typed-idle-divider-and-root-registers
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (s03-head-saved-cursor prior))
       (registers (s03-iterative-engine-saved engine prior)))
    (implies (and (member-eq engine '(:root :divider)) (s03-typed-idle-engine-p engine registers)
                  (s03-head-live-cursor-p cursor) (equal (s03-core-saved-fault prior) 0)
                  (equal (car pins) 1) (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (s03-iterative-engine-saved engine next) registers)))
  :hints (("Goal"
           :use (s03-a-released-live-head-clock-exposes-its-exact-clear-or-tied-mac-opcode
                 stories260k-fit03-a-released-unselected-iterative-engine-continues-to-hold-its-typed-idle-registers)
           :in-theory (union-theories '(s03-head-reset-released-and-not-cancelled-p s03-iterative-opcode
                                        member-equal (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
