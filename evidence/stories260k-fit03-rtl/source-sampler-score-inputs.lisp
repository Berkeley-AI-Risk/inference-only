(in-package "SV")
(include-book "source-sampler-score-pass"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-trace"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-field-selection-containing-all-names-preserves-their-words
  (implies (and (subsetp-equal names keep) (true-listp words) (equal (len names) (len words)))
    (equal (s03-select-sampler-field-expressions keep names words) words))
  :hints (("Goal" :induct (s03-select-sampler-field-expressions keep names words)
           :in-theory (enable s03-select-sampler-field-expressions subsetp-equal)))))

(local (defthmd s03-selecting-all-the-declared-sampler-fields-returns-the-register-list
  (implies (and (true-listp words) (equal (len words) 18))
    (equal (s03-select-sampler-field-expressions *s03-sampler-storage-names* *s03-sampler-storage-names* words)
           words))
  :hints (("Goal"
           :use ((:instance s03-a-field-selection-containing-all-names-preserves-their-words
                           (keep *s03-sampler-storage-names*) (names *s03-sampler-storage-names*)))
           :in-theory (union-theories '((:e subsetp-equal) (:e len)) (theory 'minimal-theory))))))

(defthmd s03-released-idle-sampler-with-no-writes-holds-all-saved-registers
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0))
    (equal (s03-sampler-local-clock saved (list 1 0 0 seed 0 index score) rom) saved))
  :hints (("Goal"
           :use (stories260k-fit03-live-sampler-clock-keeps-the-saved-values-of-unwritten-registers
                 (:instance s03-local-sampler-clock-returns-the-complete-register-list
                            (inputs (list 1 0 0 seed 0 index score))))
           :in-theory (union-theories '(s03-typed-sampler-registers-p
                                       s03-selecting-all-the-declared-sampler-fields-returns-the-register-list
                                       (:e s03-sampler-phase-retained-fields) member-equal (:e member-equal)
                                       car-cons cdr-cons cons-equal (:e equal) (:e not))
                                      (theory 'minimal-theory)))))

(defconst *s03-seed-disabled-sampler-equations*
  (svexlist-rewrite-top (svexlist-compose *s03-sampler-source-local-next* '(("seed_write" . 0)))))

(local (defthm s03-disabled-seed-equations-have-no-pending-seed-dependency
  (not (member-equal "seed_in" (svexlist-vars *s03-seed-disabled-sampler-equations*)))
  :rule-classes nil))

(local (defthmd s03-evaluating-a-seed-disabled-cut-installs-the-zero-enable
  (equal (svexlist-eval (svexlist-rewrite-top (svexlist-compose xs '(("seed_write" . 0)))) env)
         (svexlist-eval xs (acons "seed_write" 0 env)))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-rewrite-top-correct svexlist-eval-of-svexlist-compose
                                       svex-alist-eval svex-alist-eval-aux svex-eval-of-quoted
                                       car-cons cdr-cons binary-append acons
                                       (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-pinning-an-existing-seed-write-low-keeps-the-clock-environment
  (let ((env (s03-local-sampler-clock-environment saved (list 1 0 0 seed write index score) rom)))
    (svex-envs-agree vars (acons "seed_write" 0 env) env))
  :hints (("Goal"
           :in-theory (enable svex-envs-agree-by-witness s03-local-sampler-clock-environment
                              svex-env-lookup svex-env-fix)))))

(local (defthmd s03-a-local-sampler-edge-without-seed-write-evaluates-the-seed-disabled-equations
  (equal (s03-sampler-local-clock saved (list 1 0 0 seed write index score) rom)
         (svexlist-eval *s03-seed-disabled-sampler-equations*
                        (s03-local-sampler-clock-environment saved (list 1 0 0 seed write index score) rom)))
  :hints (("Goal"
           :use ((:instance s03-evaluating-a-seed-disabled-cut-installs-the-zero-enable
                            (xs *s03-sampler-source-local-next*)
                            (env (s03-local-sampler-clock-environment saved (list 1 0 0 seed write index score) rom)))
                 (:instance s03-pinning-an-existing-seed-write-low-keeps-the-clock-environment
                            (vars (svexlist-vars *s03-sampler-source-local-next*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-sampler-source-local-next*)
                            (env1 (acons "seed_write" 0
                                          (s03-local-sampler-clock-environment saved (list 1 0 0 seed write index score) rom)))
                            (env2 (s03-local-sampler-clock-environment saved (list 1 0 0 seed write index score) rom))))
           :in-theory (union-theories '(s03-sampler-local-clock s03-local-sampler-clock-environment
                                       (:e svexlist-compose) (:e svexlist-rewrite-top))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-different-inactive-seed-payloads-agree-on-the-active-variables
  (implies (not (member-equal "seed_in" (svarlist-fix vars)))
    (svex-envs-agree vars
             (s03-local-sampler-clock-environment saved (list 1 0 0 seed 1 index score) rom)
             (s03-local-sampler-clock-environment saved (list 1 0 0 0 1 index score) rom)))
  :hints (("Goal"
           :in-theory (enable svex-envs-agree-by-witness s03-local-sampler-clock-environment
                              svex-env-lookup svex-env-fix)))))

(defthmd s03-an-accepted-idle-score-clock-is-independent-of-the-inactive-seed-bus
  (equal (s03-sampler-local-clock saved (list 1 0 0 seed 1 index score) acl2::*s03-packed-sampling-image*)
         (s03-local-score-edge saved index score))
  :hints (("Goal"
           :use (s03-disabled-seed-equations-have-no-pending-seed-dependency
                 (:instance s03-a-local-sampler-edge-without-seed-write-evaluates-the-seed-disabled-equations
                            (write 1) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-a-local-sampler-edge-without-seed-write-evaluates-the-seed-disabled-equations
                            (seed 0) (write 1) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-different-inactive-seed-payloads-agree-on-the-active-variables
                            (vars (svexlist-vars *s03-seed-disabled-sampler-equations*))
                            (rom acl2::*s03-packed-sampling-image*))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-seed-disabled-sampler-equations*)
                            (env1 (s03-local-sampler-clock-environment
                                   saved (list 1 0 0 seed 1 index score) acl2::*s03-packed-sampling-image*))
                            (env2 (s03-local-sampler-clock-environment
                                   saved (list 1 0 0 0 1 index score) acl2::*s03-packed-sampling-image*))))
           :in-theory (union-theories '(s03-local-score-edge (:e svarlist-fix) (:e svexlist-vars) (:e member-equal))
                                      (theory 'minimal-theory)))))

(defund s03-released-score-input-p (input)
  (and (equal (len input) 7) (equal (car input) 1)
       (equal (cadr input) 0) (equal (caddr input) 0)
       (or (equal (car (cddddr input)) 0) (equal (car (cddddr input)) 1))))

(defun s03-ordered-score-inputs-p (inputs scores index)
  (if (endp inputs) (endp scores)
    (let* ((input (car inputs)) (write (car (cddddr input))))
      (and (s03-released-score-input-p input)
           (if (equal write 1)
               (and (consp scores) (equal (cadr (cddddr input)) index)
                    (equal (caddr (cddddr input)) (car scores))
                    (or (< index 511) (endp (cdr inputs)))
                    (s03-ordered-score-inputs-p (cdr inputs) (cdr scores) (1+ index)))
             (s03-ordered-score-inputs-p (cdr inputs) scores index))))))

(defun s03-run-score-input-history (inputs saved)
  (if (endp inputs) saved
    (s03-run-score-input-history (cdr inputs)
      (s03-sampler-local-clock saved (car inputs) acl2::*s03-packed-sampling-image*))))

(local (defthm s03-ordered-score-input-normalization-keeps-the-full-clock
  (implies (and (true-listp input) (s03-released-score-input-p input)
                (s03-typed-sampler-registers-p saved) (equal (car saved) 0))
    (equal (s03-sampler-local-clock saved input acl2::*s03-packed-sampling-image*)
           (if (equal (car (cddddr input)) 1)
               (s03-local-score-edge saved (cadr (cddddr input)) (caddr (cddddr input)))
             saved)))
  :hints (("Goal"
           :use ((:instance s03-released-idle-sampler-with-no-writes-holds-all-saved-registers
                            (seed (cadddr input)) (index (cadr (cddddr input))) (score (caddr (cddddr input)))
                            (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-an-accepted-idle-score-clock-is-independent-of-the-inactive-seed-bus
                            (seed (cadddr input)) (index (cadr (cddddr input))) (score (caddr (cddddr input)))))
           :in-theory (e/d (s03-released-score-input-p s03-typed-sampler-registers-p true-listp len)
                           (s03-sampler-local-clock s03-local-score-edge
                            s03-four-state-words-fit-the-declared-widths-p))))
  :rule-classes nil))

(defun s03-true-list-rows-p (rows)
  (if (endp rows) t (and (true-listp (car rows)) (s03-true-list-rows-p (cdr rows)))))

(local (defun s03-ordered-score-input-induction (inputs scores index saved)
  (if (endp inputs) (list scores index saved)
    (if (equal (car (cddddr (car inputs))) 1)
        (s03-ordered-score-input-induction (cdr inputs) (cdr scores) (1+ index)
          (s03-local-score-edge saved index (car scores)))
      (s03-ordered-score-input-induction (cdr inputs) scores index saved)))))

(defthm stories260k-fit03-released-idle-sampler-score-history-captures-each-supplied-ordered-write
  (implies (and (s03-ordered-score-inputs-p inputs scores index) (s03-true-list-rows-p inputs)
                (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (natp index) (<= (+ index (len scores)) 512) (s03-score-words-p scores)
                (or (equal index 0) (unsigned-byte-p 40 (cadddr saved))))
    (equal (s03-run-score-input-history inputs saved) (s03-run-local-score-pass scores index saved)))
  :hints (("Goal" :induct (s03-ordered-score-input-induction inputs scores index saved)
           :in-theory (disable s03-sampler-local-clock s03-local-score-edge s03-typed-sampler-registers-p
                               s03-released-score-input-p true-listp))
          ("Subgoal *1/2"
           :use ((:instance s03-ordered-score-input-normalization-keeps-the-full-clock (input (car inputs)))
                 (:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor (score (car scores))))
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-sampler-local-clock s03-local-score-edge s03-typed-sampler-registers-p
                            s03-released-score-input-p s03-maximum-word true-listp)))
          ("Subgoal *1/3"
           :use ((:instance s03-ordered-score-input-normalization-keeps-the-full-clock (input (car inputs))))
           :in-theory (disable s03-sampler-local-clock s03-local-score-edge s03-typed-sampler-registers-p
                               s03-released-score-input-p true-listp)))
  :rule-classes nil)

(local (defthmd s03-each-measured-sampler-input-record-is-a-true-list
  (s03-true-list-rows-p (s03-sampler-contact-history pins prior common))
  :hints (("Goal" :induct (s03-sampler-contact-history pins prior common)
           :in-theory (e/d (s03-measured-paths) (s03-configured-source-edge))))))

(local (defthmd s03-last-record-of-the-local-score-history-is-the-saved-state-after-it
  (implies (consp inputs)
    (equal (car (last (s03-sampler-local-state-history inputs saved)))
           (s03-run-score-input-history inputs saved)))
  :hints (("Goal" :induct (s03-run-score-input-history inputs saved)
           :in-theory (e/d (last) (s03-sampler-local-clock))))))

(defthm stories260k-fit03-a-measured-released-score-stream-clocks-the-supplied-words-into-the-sampler
  (let* ((inputs (s03-sampler-contact-history pins prior common))
         (saved (s03-service-sampler-state prior)))
    (implies (and (consp inputs) (s03-ordered-score-inputs-p inputs scores 0)
                  (s03-typed-sampler-registers-p saved)
                  (equal (car saved) 0) (s03-score-words-p scores) (<= (len scores) 512))
      (equal (car (last (s03-sampler-saved-state-history pins prior common)))
             (s03-run-local-score-pass scores 0 saved))))
  :hints (("Goal"
           :use (stories260k-fit03-sampler-state-history-is-generated-by-the-measured-sampler-inputs
                 s03-each-measured-sampler-input-record-is-a-true-list
                 (:instance s03-last-record-of-the-local-score-history-is-the-saved-state-after-it
                            (inputs (s03-sampler-contact-history pins prior common))
                            (saved (s03-service-sampler-state prior)))
                 (:instance stories260k-fit03-released-idle-sampler-score-history-captures-each-supplied-ordered-write
                            (inputs (s03-sampler-contact-history pins prior common))
                            (saved (s03-service-sampler-state prior)) (index 0)))
           :in-theory (union-theories '((:e <) (:e equal) (:e natp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
