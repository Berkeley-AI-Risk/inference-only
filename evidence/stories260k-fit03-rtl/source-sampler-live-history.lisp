(in-package "SV")
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-live-sampler-phase-p (saved)
  (member-equal (car saved) '(1 2 3 4 5 6 7 8 9)))

(local (defthmd s03-live-sampler-environment-lookup-ignores-inactive-payloads
  (implies (not (member-equal (svar-fix var) '("seed_in" "score_index" "score")))
    (equal (svex-env-lookup var (s03-live-local-clock-environment saved seed index score rom))
           (svex-env-lookup var (s03-live-local-clock-environment saved 0 0 0 rom))))
  :hints (("Goal"
           :in-theory (enable s03-live-local-clock-environment s03-local-sampler-clock-environment
                              svex-env-lookup svex-env-fix)))))

(local (defthmd s03-disjoint-lists-do-not-share-a-member
  (implies (and (not (intersectp-equal xs ys)) (member-equal x xs))
    (not (member-equal x ys)))
  :hints (("Goal" :induct (member-equal x xs)
           :in-theory (union-theories '(member-equal intersectp-equal) (theory 'minimal-theory))))))

(local (defthmd s03-live-sampler-environments-agree-despite-inactive-payloads
  (implies (not (intersectp-equal (svarlist-fix vars) '("seed_in" "score_index" "score")))
    (svex-envs-agree vars (s03-live-local-clock-environment saved seed index score rom)
                        (s03-live-local-clock-environment saved 0 0 0 rom)))
  :hints (("Goal"
           :use ((:instance svex-envs-agree-by-witness
                            (x (s03-live-local-clock-environment saved seed index score rom))
                            (y (s03-live-local-clock-environment saved 0 0 0 rom)))
                 (:instance s03-disjoint-lists-do-not-share-a-member
                            (xs (svarlist-fix vars)) (ys '("seed_in" "score_index" "score"))
                            (x (svar-fix (svex-envs-disagree-witness vars
                                          (s03-live-local-clock-environment saved seed index score rom)
                                          (s03-live-local-clock-environment saved 0 0 0 rom)))))
                 (:instance s03-live-sampler-environment-lookup-ignores-inactive-payloads
                            (var (svex-envs-disagree-witness vars
                                   (s03-live-local-clock-environment saved seed index score rom)
                                   (s03-live-local-clock-environment saved 0 0 0 rom)))))
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-live-sampler-dependencies-exclude-the-inactive-payloads
  (implies (s03-live-sampler-phase-p saved)
    (not (intersectp-equal
           (svarlist-fix (svexlist-vars (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved))))
           '("seed_in" "score_index" "score"))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-live-sampler-phase-p member-equal (:e equal)
                                       (:e intersectp-equal) (:e svarlist-fix) (:e svexlist-vars)
                                       (:e s03-specialize-live-row-equations))
                                      (theory 'minimal-theory))))))

(defthmd s03-sampler-clock-with-inactive-write-enables-is-independent-of-the-payloads
  (implies (and (equal (len saved) 18) (s03-live-sampler-phase-p saved))
    (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom)
           (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) rom)))
  :hints (("Goal"
           :use (s03-live-sampler-dependencies-exclude-the-inactive-payloads
                 s03-live-local-sampler-clock-evaluates-all-specialized-fields
                 (:instance s03-live-local-sampler-clock-evaluates-all-specialized-fields (seed 0) (index 0) (score 0))
                 (:instance s03-live-sampler-environments-agree-despite-inactive-payloads
                            (vars (svexlist-vars
                                    (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)))))
                 (:instance svexlist-eval-when-envs-agree
                            (x (s03-specialize-live-row-equations *s03-sampler-source-local-next* (car saved)))
                            (env1 (s03-live-local-clock-environment saved seed index score rom))
                            (env2 (s03-live-local-clock-environment saved 0 0 0 rom))))
           :in-theory (union-theories '(s03-live-sampler-phase-p member-equal (:e equal) (:e integerp))
                                      (theory 'minimal-theory)))))

(defund s03-source-isolated-sampler-controls-p (inputs)
  (equal inputs (list 1 0 0 (nth 3 inputs) 0 (nth 5 inputs) (nth 6 inputs))))

(local (defthmd s03-source-isolated-sampler-clock-ignores-inactive-contact-payloads
  (implies (and (s03-source-isolated-sampler-controls-p inputs) (equal (len saved) 18)
                (s03-live-sampler-phase-p saved))
    (equal (s03-sampler-local-clock saved inputs rom)
           (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) rom)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s03-sampler-clock-with-inactive-write-enables-is-independent-of-the-payloads
                            (seed (nth 3 inputs)) (index (nth 5 inputs)) (score (nth 6 inputs))))
           :in-theory (union-theories '(s03-source-isolated-sampler-controls-p) (theory 'minimal-theory))))))

(defun s03-isolated-sampler-history (edges saved)
  (if (endp edges) nil
    (let ((next (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) acl2::*s03-packed-sampling-image*)))
      (cons next (s03-isolated-sampler-history (cdr edges) next)))))

(defun s03-active-isolated-sampler-input-history-p (inputs saved)
  (if (endp inputs) t
    (and (s03-live-sampler-phase-p saved)
         (s03-source-isolated-sampler-controls-p (car inputs))
         (s03-active-isolated-sampler-input-history-p (cdr inputs)
           (s03-sampler-local-clock saved '(1 0 0 0 0 0 0) acl2::*s03-packed-sampling-image*)))))

(local (defthmd s03-isolated-sampler-trace-is-the-local-clock-trace
  (implies (and (equal (len saved) 18)
                (s03-active-isolated-sampler-input-history-p inputs saved))
    (equal (s03-sampler-local-state-history inputs saved) (s03-isolated-sampler-history inputs saved)))
  :hints (("Goal"
           :induct (s03-active-isolated-sampler-input-history-p inputs saved)
           :in-theory (union-theories '(s03-active-isolated-sampler-input-history-p s03-isolated-sampler-history
                                       s03-sampler-local-state-history
                                       s03-source-isolated-sampler-clock-ignores-inactive-contact-payloads
                                       s03-local-sampler-clock-returns-the-complete-register-list
                                       car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-configured-active-sampler-follows-its-isolated-clock-with-writes-inactive
  (let ((controls (s03-sampler-contact-history pins prior common))
        (saved (s03-service-sampler-state prior)))
    (implies (s03-active-isolated-sampler-input-history-p controls saved)
      (equal (s03-sampler-saved-state-history pins prior common)
             (s03-isolated-sampler-history controls saved))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                 (:instance s03-isolated-sampler-trace-is-the-local-clock-trace
                            (inputs (s03-sampler-contact-history pins prior common))
                            (saved (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-service-sampler-state len-of-svexlist-eval (:e len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
