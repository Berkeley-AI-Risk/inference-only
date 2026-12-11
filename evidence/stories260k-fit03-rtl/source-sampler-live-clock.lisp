(in-package "SV")
(include-book "source-sampler-row-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-phase-frames"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-live-local-clock-environment (saved seed index score rom)
  (s03-local-sampler-clock-environment saved (list 1 0 0 seed 0 index score) rom))

(local (defthmd s03-live-local-svex-environment-has-the-forced-controls
  (implies (equal (len saved) 18)
    (let ((env (s03-live-local-clock-environment saved seed index score rom)))
      (equal (svex-env-lookup key (append (s03-live-sampler-env (car saved) nil) env))
             (svex-env-lookup key env))))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              s03-live-sampler-env svex-env-lookup svex-env-fix s14-old-pin)))))

(local (defthmd s03-live-local-clock-environments-agree
  (implies (equal (len saved) 18)
    (let ((env (s03-live-local-clock-environment saved seed index score rom)))
      (svex-envs-agree vars (append (s03-live-sampler-env (car saved) nil) env) env)))
  :hints (("Goal"
           :induct (svex-envs-agree vars
                                   (append (s03-live-sampler-env (car saved) nil)
                                           (s03-live-local-clock-environment saved seed index score rom))
                                   (s03-live-local-clock-environment saved seed index score rom))
           :in-theory (union-theories '(svex-envs-agree s03-live-local-svex-environment-has-the-forced-controls)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-specialized-live-clock-controls-evaluate-to-themselves
  (implies (integerp phase)
    (equal (svex-alist-eval (s03-live-sampler-env phase nil) env)
           (s03-live-sampler-env phase nil)))
  :hints (("Goal" :in-theory (enable s03-live-sampler-env svex-alist-eval svex-alist-eval-aux
                                     svex-eval svex-kind svex-quote->val s14-old-pin 4vec-p-when-integerp)))))

(defthmd s03-live-local-sampler-clock-evaluates-all-specialized-fields
  (implies (and (equal (len saved) 18) (integerp (car saved)))
    (let ((env (s03-live-local-clock-environment saved seed index score rom)))
      (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
             (svexlist-eval (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)) env))))
  :hints (("Goal"
           :use ((:instance s03-live-local-clock-environments-agree (vars (svexlist-vars *s03-sampler-source-local-next*)))
                 (:instance s03-specialized-live-clock-controls-evaluate-to-themselves
                            (phase (car saved)) (env (s03-live-local-clock-environment saved seed index score rom)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-sampler-source-local-next*)
                            (env1 (append (s03-live-sampler-env (car saved) nil)
                                          (s03-live-local-clock-environment saved seed index score rom)))
                            (env2 (s03-live-local-clock-environment saved seed index score rom))))
           :in-theory (union-theories '(s03-specialize-live-row-equations return-last svexlist-rewrite-top-correct
                                       svexlist-eval-of-svexlist-compose s03-sampler-local-clock
                                       s03-local-sampler-clock-environment s03-live-local-clock-environment)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-select-live-clock-fields-commutes-with-evaluation
  (implies (equal (len names) (len equations))
    (equal (s03-select-sampler-field-expressions keep names (svexlist-eval equations env))
           (svexlist-eval (s03-select-sampler-field-expressions keep names equations) env)))
  :hints (("Goal" :induct (s03-select-sampler-field-expressions keep names equations)
           :in-theory (enable s03-select-sampler-field-expressions svexlist-eval)))))

(defund s03-live-sampler-written-fields (phase)
  (cdr (assoc-equal phase *s03-sampler-phase-writes*)))

(defund s03-live-sampler-phase-written-equations (phase)
  (s03-select-sampler-field-expressions (s03-live-sampler-written-fields phase) *s03-sampler-storage-names*
                                        (s03-specialize-live-row-equations *s03-sampler-source-local-next* phase)))

(defund s03-direct-sampler-phase-written-equations (phase)
  (let ((names (intersection-equal *s03-sampler-storage-names* (s03-live-sampler-written-fields phase))))
    (s03-specialize-live-row-equations (s03-sampler-rising-equations names) phase)))

(local (defthmd s03-specialized-phase-writes-denote-the-extracted-updates
  (implies (member-equal phase '(1 2 3 4 5 6 7 8 9))
    (equal (s03-live-sampler-phase-written-equations phase) (s03-direct-sampler-phase-written-equations phase)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-live-sampler-phase-written-equations)
                                       (:e s03-direct-sampler-phase-written-equations) member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-sampler-clock-writes-exactly-the-extracted-phase-updates
  (implies (and (equal (len saved) 18) (member-equal (car saved) '(1 2 3 4 5 6 7 8 9)))
    (let* ((phase (car saved))
           (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom))
           (outputs (s03-select-sampler-field-expressions (s03-live-sampler-written-fields phase)
                                                          *s03-sampler-storage-names* next)))
      (equal outputs
             (svexlist-eval (s03-direct-sampler-phase-written-equations phase)
                            (s03-live-local-clock-environment saved seed index score rom)))))
  :hints (("Goal"
           :use (s03-live-local-sampler-clock-evaluates-all-specialized-fields
                 (:instance s03-specialized-phase-writes-denote-the-extracted-updates (phase (car saved)))
                 (:instance s03-select-live-clock-fields-commutes-with-evaluation
                            (names *s03-sampler-storage-names*) (keep (s03-live-sampler-written-fields (car saved)))
                            (equations (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)))
                            (env (s03-live-local-clock-environment saved seed index score rom))))
           :in-theory (union-theories '(s03-live-sampler-phase-written-equations len-of-svexlist-rewrite-top
                                       s03-specialize-live-row-equations len-of-svexlist-compose return-last (:e len)
                                       member-equal (:e equal) (:e integerp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-local-retained-fields-use-the-checked-frame
  (implies (member-equal phase '(0 1 2 3 4 5 6 7 8 9))
    (equal (s03-select-sampler-field-expressions (s03-sampler-phase-retained-fields phase)
                                                *s03-sampler-storage-names*
                                                (s03-specialize-live-row-equations *s03-sampler-source-local-next* phase))
           (s03-sampler-phase-next-fields phase)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-select-sampler-field-expressions) (:e s03-sampler-phase-retained-fields)
                                       (:e s03-specialize-live-row-equations) (:e s03-sampler-phase-next-fields)
                                       member-equal (:e equal))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-local-sampler-clock-preserves-the-unwritten-phase-registers
  (implies (and (equal (len saved) 18) (member-equal (car saved) '(0 1 2 3 4 5 6 7 8 9)))
    (let* ((phase (car saved))
           (next (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)))
      (equal (s03-select-sampler-field-expressions (s03-sampler-phase-retained-fields phase)
                                                  *s03-sampler-storage-names* next)
             (svexlist-eval (s03-sampler-phase-before-fields phase)
                            (s03-live-local-clock-environment saved seed index score rom)))))
  :hints (("Goal"
           :use (s03-live-local-sampler-clock-evaluates-all-specialized-fields
                 (:instance stories260k-fit03-sampler-live-phases-preserve-unwritten-fields
                            (phase (car saved)) (env (s03-live-local-clock-environment saved seed index score rom)))
                 (:instance s03-local-retained-fields-use-the-checked-frame (phase (car saved)))
                 (:instance s03-select-live-clock-fields-commutes-with-evaluation
                            (names *s03-sampler-storage-names*) (keep (s03-sampler-phase-retained-fields (car saved)))
                            (equations (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)))
                            (env (s03-live-local-clock-environment saved seed index score rom))))
           :in-theory (union-theories '(len-of-svexlist-rewrite-top s03-specialize-live-row-equations
                                       len-of-svexlist-compose return-last (:e len) member-equal (:e equal) (:e integerp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
