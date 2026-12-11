(in-package "SV")
(include-book "source-head-prepared-sampler"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-generator-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/last" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-local-score-edge-rng-cuts-depend-only-on-phase-row-and-the-four-old-words
  (svex-envs-agree (svexlist-vars *s03-local-generator-next-equations*)
    (s03-local-sampler-clock-environment saved (list 1 0 0 0 1 index score) acl2::*s03-packed-sampling-image*)
    (s03-seed-rising-env 1 0 0 0 (car saved) (cadr saved) (s03-local-sampler-generator saved)))
  :hints (("Goal"
           :in-theory (enable s03-local-sampler-clock-environment svex-envs-agree
                              svex-env-lookup svex-env-fix s14-old-pin nth
                              s03-seed-rising-env s03-local-sampler-generator)))))

(local (fgl::def-fgl-thm s03-the-inactive-score-edge-generator-cut-holds-both-pairs
  (implies (and (unsigned-byte-p 9 row-upper) (unsigned-byte-p 9 row-lower)
                (unsigned-byte-p 64 seed-lo) (unsigned-byte-p 64 seed-hi)
                (unsigned-byte-p 64 state-lo) (unsigned-byte-p 64 state-hi))
    (let ((old (list seed-lo seed-hi state-lo state-hi)))
      (equal (svexlist-eval *s03-local-generator-next-equations*
                           (s03-seed-rising-env 1 0 0 0 0 (4vec row-upper row-lower) old))
             old)))
  :rule-classes nil))

(local (defthmd s03-the-stored-idle-sampler-row-has-two-ninth-bit-rails
  (implies (s03-typed-sampler-registers-p saved)
    (and (4vec-p (cadr saved))
         (unsigned-byte-p 9 (4vec->upper (cadr saved)))
         (unsigned-byte-p 9 (4vec->lower (cadr saved)))))
  :hints (("Goal" :in-theory (enable s03-typed-sampler-registers-p s03-four-state-words-fit-the-declared-widths-p)))))

(local (defthmd s03-the-local-score-clock-evaluates-in-its-explicit-input-environment
  (equal (s03-local-score-edge saved index score)
         (svexlist-eval *s03-sampler-source-local-next*
           (s03-local-sampler-clock-environment saved (list 1 0 0 0 1 index score)
                                                acl2::*s03-packed-sampling-image*)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-local-score-edge s03-sampler-local-clock s03-local-sampler-clock-environment)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-idle-score-write-does-not-change-the-generator-words
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (s03-local-sampler-generator-defined-p saved))
    (equal (s03-local-sampler-generator (s03-local-score-edge saved index score))
           (s03-local-sampler-generator saved)))
  :hints (("Goal"
           :use (s03-the-local-score-clock-evaluates-in-its-explicit-input-environment
                 s03-local-score-edge-rng-cuts-depend-only-on-phase-row-and-the-four-old-words
                 s03-the-stored-idle-sampler-row-has-two-ninth-bit-rails
                 (:instance 4vec-elim (x (cadr saved)))
                 (:instance s03-four-generator-projections-commute-with-the-local-sampler-evaluation
                            (expressions *s03-sampler-source-local-next*)
                            (env (s03-local-sampler-clock-environment
                                  saved (list 1 0 0 0 1 index score) acl2::*s03-packed-sampling-image*)))
                 (:instance svexlist-eval-when-envs-agree
                            (x *s03-local-generator-next-equations*)
                            (env1 (s03-local-sampler-clock-environment
                                   saved (list 1 0 0 0 1 index score) acl2::*s03-packed-sampling-image*))
                            (env2 (s03-seed-rising-env 1 0 0 0 (car saved) (cadr saved) (s03-local-sampler-generator saved))))
                 (:instance s03-the-inactive-score-edge-generator-cut-holds-both-pairs
                            (row-upper (4vec->upper (cadr saved))) (row-lower (4vec->lower (cadr saved)))
                            (seed-lo (nth 11 saved)) (seed-hi (nth 12 saved))
                            (state-lo (nth 13 saved)) (state-hi (nth 14 saved))))
           :in-theory (union-theories '(s03-local-sampler-generator s03-local-sampler-generator-defined-p
                                        (:e s03-local-sampler-generator) (:e nth) (:e len) (:e <) (:e equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-nonempty-score-pass-within-the-vocabulary-has-a-legal-current-index
  (implies (and (consp scores) (natp index) (<= (+ index (len scores)) 512))
    (and (unsigned-byte-p 9 index)
         (implies (equal index 511) (not (consp (cdr scores))))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p len natp)))))

(local (defthmd s03-a-complete-defined-local-score-pass-preserves-the-generator-words
  (implies (and (s03-typed-sampler-registers-p saved) (equal (car saved) 0)
                (s03-local-sampler-generator-defined-p saved)
                (natp index) (<= (+ index (len scores)) 512)
                (s03-score-words-p scores)
                (or (equal index 0) (unsigned-byte-p 40 (cadddr saved))))
    (equal (s03-local-sampler-generator (s03-run-local-score-pass scores index saved))
           (s03-local-sampler-generator saved)))
  :hints (("Goal" :induct (s03-run-local-score-pass scores index saved)
           :in-theory (e/d (s03-local-sampler-generator s03-local-sampler-generator-defined-p)
                           (s03-local-score-edge s03-typed-sampler-registers-p unsigned-byte-p nth)))
          ("Subgoal *1/2"
           :cases ((equal index 511))
           :use (s03-a-nonempty-score-pass-within-the-vocabulary-has-a-legal-current-index
                 (:instance s03-an-idle-score-write-does-not-change-the-generator-words (score (car scores)))
                 (:instance s03-typed-local-score-clock-updates-its-signed-maximum-and-cursor (score (car scores))))))))

(local (defthm s03-each-observed-score-index-has-exactly-one-supplied-score
  (equal (len (s03-sampler-observed-write-scores controls))
         (len (s03-sampler-observed-write-indices controls)))
  :hints (("Goal" :induct (s03-sampler-observed-write-scores controls)))))

(local (defthmd s03-the-final-observed-sampler-state-is-the-saved-state-after-the-whole-nonempty-trace
  (implies (consp pins)
    (equal (car (last (s03-sampler-saved-state-history pins prior common)))
           (s03-service-sampler-state (s03-service-state-after-pins pins prior common))))
  :hints (("Goal" :induct (s03-service-state-after-pins pins prior common)
           :in-theory (enable s03-sampler-saved-state-history s03-service-state-after-pins last))
          ("Subgoal *1/2" :cases ((consp (cdr pins))) :in-theory (disable s03-configured-source-edge
                                                                         s03-service-sampler-state)))))

(local (defthmd s03-a-nonempty-physical-trace-supplies-a-nonempty-sampler-observation-list
  (implies (consp pins) (consp (s03-sampler-contact-history pins prior common)))
  :hints (("Goal" :expand ((s03-sampler-contact-history pins prior common))
           :in-theory (union-theories '(endp atom (:e endp))
                                       (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-complete-released-logit-head-preserves-its-defined-entry-generator-words
  (b* (((mv & & released) (s03-run-measured-head-score-clocks pins prior common))
       (controls (s03-sampler-contact-history pins prior common))
       (scores (s03-sampler-observed-write-scores controls))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state (s03-service-state-after-pins pins prior common))))
    (implies (and (equal (len pins) 266240)
                  (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0) released
                  (equal (car saved) 0) (s03-score-words-p scores)
                  (s03-local-sampler-generator-defined-p saved))
      (equal (s03-local-sampler-generator after) (s03-local-sampler-generator saved))))
  :hints (("Goal"
           :use (stories260k-fit03-the-complete-source-head-delivers-the-512-ordered-indices-to-the-sampler
                 stories260k-fit03-a-released-live-head-history-supplies-the-physical-score-capture-controls
                 (:instance s03-a-released-measured-score-window-with-consecutive-indices-loads-its-observed-words
                            (controls (s03-sampler-contact-history pins prior common)) (index 0))
                 (:instance s03-each-observed-score-index-has-exactly-one-supplied-score
                            (controls (s03-sampler-contact-history pins prior common)))
                 s03-the-final-observed-sampler-state-is-the-saved-state-after-the-whole-nonempty-trace
                 s03-a-nonempty-physical-trace-supplies-a-nonempty-sampler-observation-list
                 (:instance stories260k-fit03-a-measured-released-score-stream-clocks-the-supplied-words-into-the-sampler
                            (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history pins prior common))))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (env prior))
                 (:instance s03-a-complete-defined-local-score-pass-preserves-the-generator-words
                            (saved (s03-service-sampler-state prior)) (index 0)
                            (scores (s03-sampler-observed-write-scores (s03-sampler-contact-history pins prior common)))))
           :in-theory (union-theories '((:e s03-head-live-cursor-p) (:e s03-head-clocks-left)
                                        acl2::len-when-atom (:e natp) (:e binary-+) (:e <) (:e equal) car-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
