(in-package "SV")
(include-book "source-post-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-scalar-registers" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-scalar-locals (storep)
  (if storep (s260-scalar-store-fields) (s260-scalar-capture-fields)))

(defund s03-scalar-contacts (storep)
  (s260-child-paths '("core")
    (if storep (s260-scalar-old-names) (s260-scalar-names *s14-scalar-bank-list*))))

(defund s03-saved-scalar-words (storep saved)
  (svexlist-eval (s03-work-low-equations (s03-scalar-contacts storep)) saved))

(defund s03-scalar-source-expressions (storep)
  (if storep (s260-scalar-stored-expression) (s260-scalar-capture-expression *s14-scalar-bank-list*)))

(defund s03-scalar-port-environment (storep pre)
  (let ((locals (s03-scalar-locals storep)))
    (pairlis$ locals (s03-measured-paths (s260-child-paths '("core") locals) pre))))

(local (defthmd s03-the-measured-scalar-registers-and-latches-follow-the-source-bank-equations
  (implies (booleanp storep)
   (let ((locals (s03-scalar-locals storep))
         (outputs (s03-scalar-contacts storep)))
    (and (s03-contact-saved-state-check-p outputs)
         (s03-post-probe-cut-p locals (s260-child-paths '("core") locals) outputs
                               (s03-scalar-source-expressions storep)))))
  :hints (("Goal" :cases ((equal storep t) (equal storep nil))
           :in-theory (union-theories '(booleanp (:e s03-scalar-locals) (:e s03-scalar-contacts) (:e s260-child-paths)
                                        (:e s03-scalar-source-expressions) (:e s03-contact-saved-state-check-p)
                                        (:e s03-post-probe-cut-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (booleanp storep)
      (and (equal (s03-saved-scalar-words storep prior)
                (s03-measured-paths (s03-scalar-contacts storep) pre))
         (equal (s03-saved-scalar-words storep next)
                (s03-measured-paths (s03-scalar-contacts storep) post))
         (equal (s03-saved-scalar-words storep next)
                (svexlist-eval (s03-scalar-source-expressions storep)
                               (s03-scalar-port-environment storep pre))))))
  :hints (("Goal"
           :use (s03-the-measured-scalar-registers-and-latches-follow-the-source-bank-equations
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths (s03-scalar-contacts storep)))
                 (:instance s03-checked-post-probe-cut-evaluates-the-observed-inputs-on-the-actual-clock
                            (env (s03-source-edge-environment prior pins common))
                            (locals (s03-scalar-locals storep))
                            (inputs (s260-child-paths '("core") (s03-scalar-locals storep)))
                            (outputs (s03-scalar-contacts storep))
                            (expressions (s03-scalar-source-expressions storep))))
           :in-theory (union-theories '(s03-saved-scalar-words s03-scalar-port-environment)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-the-scalar-store-cut-reads-the-measured-pc-and-store-controls
  (let ((env (s03-scalar-port-environment t pre)))
    (and (equal (svex-env-lookup "pc" env) (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
         (equal (svex-env-lookup "store" env) (svex-env-lookup (make-svar :name '("core" . "store")) pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment s03-scalar-locals s260-scalar-store-fields
                              s260-scalar-old-names s260-child-paths s03-measured-paths
                              svex-env-lookup svex-env-fastlookup)))))

(defthm stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (pc (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
       (store (svex-env-lookup (make-svar :name '("core" . "store")) pre)))
    (implies (and (natp pc) (< pc 98) (bitp store))
      (equal (s03-saved-scalar-words t next)
             (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list*
                              (caadr (nth pc *s14-pc-insns*)) store)
                            (s03-scalar-port-environment t pre)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep t))
                 (:instance s03-the-scalar-store-cut-reads-the-measured-pc-and-store-controls
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s260-scalar-store-at-pc
                            (env (s03-scalar-port-environment t
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (pc (svex-env-lookup (make-svar :name '("core" . "pc"))
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (store (svex-env-lookup (make-svar :name '("core" . "store"))
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-scalar-source-expressions (:e <) (:e booleanp) natp)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
