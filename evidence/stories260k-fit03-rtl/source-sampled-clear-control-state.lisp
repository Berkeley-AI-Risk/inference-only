(in-package "SV")
(include-book "source-sampled-clear-zero-check"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reset-control-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-pin-transition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-iterative-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/repeat" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-clear-service-control-paths*
  (append *s03-pre-head-saved-cursor-paths*
          '(("sampler" . "phase") "rx_index" "wait_clocks" "length" "cached"))))

(local (defconst *s03-clear-service-control-expressions*
  (s03-work-high-equations *s03-clear-service-control-paths*)))

(local (defconst *s03-clear-divider-state-expressions*
  (s03-iterative-high-equations (s260-engine-all-paths :divider))))

(local (defconst *s03-clear-root-state-expressions*
  (s03-iterative-high-equations (s260-engine-all-paths :root))))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-service-control-certificate*
    (s03-clear-with-nonzero-observation *s03-clear-service-control-expressions*) 0)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-divider-state-certificate*
    (s03-clear-with-nonzero-observation *s03-clear-divider-state-expressions*) 0)))

(local (make-event
  (s260-lrat-equality-event '*s03-clear-root-state-certificate*
    (s03-clear-with-nonzero-observation *s03-clear-root-state-expressions*) 0)))

(local (defthmd s03-clear-reset-conflicts-are-unsatisfiable-in-the-exact-post-equations
  (and (s03-known-measured-paths-p *s03-clear-service-control-paths* *s03-work-probe-equations*)
       (equal (len *s03-clear-service-control-expressions*) (len *s03-clear-service-control-paths*))
       (equal (len *s03-clear-divider-state-expressions*) 11)
       (equal (len *s03-clear-root-state-expressions*) 8)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-service-control-expressions*)
                               0 *s03-clear-service-control-certificate*)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-divider-state-expressions*)
                               0 *s03-clear-divider-state-certificate*)
       (s260-checked-equality-p (s03-clear-with-nonzero-observation *s03-clear-root-state-expressions*)
                               0 *s03-clear-root-state-certificate*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-known-measured-paths-p) (:e len) (:e equal)
                                        (:e s03-clear-with-nonzero-observation) (:e s260-checked-equality-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-clear-clock-zeros-the-measured-post-control-words
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (equal (s260-pin "clear" pre) 1)
      (and (equal (s03-measured-paths *s03-clear-service-control-paths* post)
                  (repeat (len *s03-clear-service-control-paths*) 0))
           (equal (s03-iterative-post (s260-engine-all-paths :divider) env) (repeat 11 0))
           (equal (s03-iterative-post (s260-engine-all-paths :root) env) (repeat 8 0)))))
  :hints (("Goal"
           :use (s03-clear-reset-conflicts-are-unsatisfiable-in-the-exact-post-equations
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-clear-service-control-paths*))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-service-control-expressions*)
                            (proof *s03-clear-service-control-certificate*))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-divider-state-expressions*)
                            (proof *s03-clear-divider-state-certificate*))
                 (:instance s03-a-checked-clear-conflict-certificate-proves-the-observations-are-zero
                            (expressions *s03-clear-root-state-expressions*)
                            (proof *s03-clear-root-state-certificate*)))
           :in-theory (union-theories '(s03-iterative-post (:e s260-engine-all-paths) (:e len) (:e repeat)
                                        (:e s03-work-high-equations) (:e s03-iterative-high-equations))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-post-clear-probes-project-the-empty-command-and-idle-controls
  (implies (equal (s03-measured-paths *s03-clear-service-control-paths* post)
                  (repeat (len *s03-clear-service-control-paths*) 0))
    (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* post) *s03-sampled-reset-core-cursor*)
         (equal (car (s03-measured-paths *s03-sampler-register-observation-paths* post)) 0)
         (equal (nth 0 (s03-measured-paths *s03-parser-and-counter-paths* post)) 0)
         (equal (nth 5 (s03-measured-paths *s03-parser-and-counter-paths* post)) 0)
         (equal (nth 6 (s03-measured-paths *s03-parser-and-counter-paths* post)) 0)
         (equal (nth 7 (s03-measured-paths *s03-parser-and-counter-paths* post)) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths nth cons-equal car-cons cdr-cons (:e len) (:e repeat))
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-parser-and-counter-words-are-saved-contact-projections
  (s03-contact-saved-state-check-p *s03-parser-and-counter-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p)) (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-released-clear-empties-the-saved-command-state-and-parks-the-working-units
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (fields (s03-saved-parser-and-counters next)))
    (implies (and (equal (car pins) 1) (equal (s260-pin "clear" pre) 1))
      (and (equal (s03-pre-head-saved-cursor next) *s03-sampled-reset-core-cursor*)
           (equal (car (s03-service-sampler-state next)) 0)
           (s03-saved-parser-matches-reference-p next nil 0)
           (equal (nth 5 fields) 0)
           (equal (nth 6 fields) 0)
           (equal (nth 7 fields) 0)
           (equal (s03-iterative-engine-saved :divider next) (repeat 11 0))
           (equal (s03-iterative-engine-saved :root next) (repeat 8 0)))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
                 s03-the-parser-and-counter-words-are-saved-contact-projections
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-parser-and-counter-paths*))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :divider))
                 (:instance stories260k-fit03-the-released-divider-and-root-registers-follow-the-checked-source-transition
                            (engine :root))
                 (:instance s03-the-clear-clock-zeros-the-measured-post-control-words
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-post-clear-probes-project-the-empty-command-and-idle-controls
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-saved-parser-and-counters s03-saved-parser-matches-reference-p
                                        s03-parser-prefix-matches-registers-p s03-parser-prefix-p
                                        (:e repeat) (:e len) (:e nth)
                                        (:e true-listp) (:e consp) (:e endp) (:e <) (:e equal)
                                        (:e member-equal) (:e car) (:e cdr))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
