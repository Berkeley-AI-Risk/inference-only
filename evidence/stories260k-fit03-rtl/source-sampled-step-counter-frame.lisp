(in-package "SV")
(include-book "source-sampled-step-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-and-counter-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/repeat" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (value-triple (acl2::tshell-ensure)))

(local (defconst *s03-step-counter-frame-paths* *s03-tape-counter-state-paths*))
(local (defconst *s03-step-counter-frame-pre* (s03-work-low-equations *s03-step-counter-frame-paths*)))
(local (defconst *s03-step-counter-frame-post* (s03-work-high-equations *s03-step-counter-frame-paths*)))
(local (defconst *s03-step-counter-frame-trigger* (car (s03-work-low-equations '("start")))))

(local (defun s03-different-four-state-counters (pre post)
  (if (endp pre) nil
    (cons (svex-call '=== (list (svex-call '=== (list (car pre) (car post))) 0))
          (s03-different-four-state-counters (cdr pre) (cdr post))))))

(local (defconst *s03-step-counter-frame-changes*
  (s03-different-four-state-counters *s03-step-counter-frame-pre* *s03-step-counter-frame-post*)))
(local (defconst *s03-step-counter-frame-conflict*
  (s03-command-with-nonzero-observation *s03-step-counter-frame-trigger* *s03-step-counter-frame-changes*)))
(local (make-event
  (s260-lrat-equality-event '*s03-step-counter-frame-certificate* *s03-step-counter-frame-conflict* 0)))

(local (defthmd s03-the-started-counter-frame-check-binds-the-actual-pre-and-post-equations
  (and (s03-known-measured-paths-p '("start") *s03-work-probe-equations*)
       (s03-known-measured-paths-p *s03-step-counter-frame-paths* *s03-work-probe-equations*)
       (equal (len *s03-step-counter-frame-pre*) 2) (equal (len *s03-step-counter-frame-post*) 2)
       (equal (len *s03-step-counter-frame-changes*) 2)
       (s260-checked-equality-p *s03-step-counter-frame-conflict* 0 *s03-step-counter-frame-certificate*))
  :hints (("Goal" :in-theory (union-theories '((:e len) (:e equal) (:e s03-known-measured-paths-p)
                                             (:e s260-checked-equality-p)) (theory 'minimal-theory))))))

(local (defthmd s03-zero-counter-differences-mean-identical-four-state-words
  (implies (and (equal (len before) (len after))
                (equal (svexlist-eval (s03-different-four-state-counters before after) env) (repeat (len before) 0)))
    (equal (svexlist-eval before env) (svexlist-eval after env)))
  :hints (("Goal" :induct (s03-different-four-state-counters before after)
           :in-theory (e/d (len repeat s03-different-four-state-counters svexlist-eval
                            svex-eval-of-svex-call svex-apply 4vec-=== bool->vec 2vec)
                           (svex-eval 4vec-fix))))))

(local (defthmd s03-the-start-probe-denotes-the-compiled-counter-frame-trigger
  (equal (s260-pin "start" (mv-nth 1 (s03-work-edge env)))
         (svex-eval *s03-step-counter-frame-trigger* env))
  :hints (("Goal"
           :use ((:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("start"))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal
                                        svexlist-eval-of-cons svexlist-eval-nil
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations)
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-step-conflict-rules-out-every-counter-change
  (implies (equal (svex-eval *s03-step-counter-frame-trigger* env) 1)
    (equal (svexlist-eval *s03-step-counter-frame-pre* env)
           (svexlist-eval *s03-step-counter-frame-post* env)))
  :hints (("Goal"
           :use (s03-the-started-counter-frame-check-binds-the-actual-pre-and-post-equations
                 (:instance s03-a-checked-command-conflict-certificate-proves-the-selected-observations-are-zero
                            (command *s03-step-counter-frame-trigger*) (checks *s03-step-counter-frame-changes*)
                            (proof *s03-step-counter-frame-certificate*))
                 (:instance s03-zero-counter-differences-mean-identical-four-state-words
                            (before *s03-step-counter-frame-pre*) (after *s03-step-counter-frame-post*)))
           :in-theory (union-theories '((:e len) (:e repeat) (:e s03-command-with-nonzero-observation)
                                        (:e s03-different-four-state-counters))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-an-accepted-step-leaves-the-actual-physical-tape-count-and-cache-count-unchanged
  (b* (((mv & pre post) (s03-work-edge env)))
    (implies (equal (s260-pin "start" pre) 1)
      (equal (s03-measured-paths *s03-tape-counter-state-paths* post)
             (s03-measured-paths *s03-tape-counter-state-paths* pre))))
  :hints (("Goal"
           :use (s03-the-started-counter-frame-check-binds-the-actual-pre-and-post-equations
                 s03-the-start-probe-denotes-the-compiled-counter-frame-trigger
                 s03-the-checked-step-conflict-rules-out-every-counter-change
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths *s03-step-counter-frame-paths*))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes (paths *s03-step-counter-frame-paths*)))
           :in-theory (union-theories '((:e s03-work-low-equations) (:e s03-work-high-equations)
                                        (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-measured-length-and-cached-pair-are-the-final-parser-observations
  (equal (s03-measured-paths *s03-tape-counter-state-paths* probe)
         (list (nth 6 (s03-measured-paths *s03-parser-and-counter-paths* probe))
               (nth 7 (s03-measured-paths *s03-parser-and-counter-paths* probe))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths nth car-cons cdr-cons
                                        (:e endp) (:e svar) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-an-accepted-step-preserves-the-two-saved-service-counters
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (equal (s260-pin "start" pre) 1)
      (and (equal (nth 6 (s03-saved-parser-and-counters next)) (nth 6 (s03-saved-parser-and-counters prior)))
           (equal (nth 7 (s03-saved-parser-and-counters next)) (nth 7 (s03-saved-parser-and-counters prior))))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-prefix-and-tape-counters-project-the-actual-prior-and-next-saved-state
                 (:instance stories260k-fit03-an-accepted-step-leaves-the-actual-physical-tape-count-and-cache-count-unchanged
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-measured-length-and-cached-pair-are-the-final-parser-observations
                            (probe (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-measured-length-and-cached-pair-are-the-final-parser-observations
                            (probe (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (env (s03-source-edge-environment prior pins common)) (paths *s03-parser-and-counter-paths*))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(cons-equal (:e s03-known-measured-paths-p)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
