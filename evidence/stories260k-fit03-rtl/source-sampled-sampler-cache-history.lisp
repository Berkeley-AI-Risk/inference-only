(in-package "SV")
(include-book "source-sampled-active-sampler-command-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-launch-and-park"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-saved-idle-head-gives-the-measured-idle-cache-guard
  (implies (equal (car (s03-head-saved-cursor prior)) 0)
    (equal (s03-head-contact "busy"
             (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
           0))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (pins pin)))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-singleton-preterminal-command-history-keeps-the-physical-cache-and-the-active-state
  (b* ((prefix (list pin))
       (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
       ((list after at reference-next cursor-next)
        (s03-run-active-sampler-command-history prefix prior edge rom sampled cursor)))
    (implies (and (acl2::tp-pins-p prefix) (< 1 left)
                  (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom sampled)
                  (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                  (s03-idle-cache-matches-reference-p cached prior ram))
      (and (s03-active-sampler-command-history-state-p after at reference-next cursor-next)
           (equal (s03-saved-local-sampler-clock-budget (s03-service-sampler-state after)) (1- left))
           (s03-idle-cache-matches-reference-p cached after ram))))
  :hints (("Goal"
           :use ((:instance s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
                            (cursor (list 1 0 0 0 0 0 0 0 cached cached)))
                 (:instance stories260k-fit03-every-related-preterminal-sampler-prefix-derives-the-measured-release-and-preserves-the-command-relation
                            (pins (list pin)))
                 (:instance s03-the-saved-idle-head-gives-the-measured-idle-cache-guard
                            (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-idle-cache-matches-reference-p s03-active-sampler-command-history-state-p
                                        s03-run-active-sampler-command-history len endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-first-pin-and-tail-of-a-short-active-sampler-history-fit-the-budget
  (implies (and (consp pins) (< (len pins) left))
    (and (< 1 left) (< (len (cdr pins)) (1- left))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd stories260k-fit03-every-released-preterminal-sampler-prefix-preserves-all-required-physical-cache-bits
  (implies (and (acl2::tp-pins-p pins)
                (< (len pins) (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))
                (acl2::s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom sampled)
                (s03-active-sampler-command-history-state-p prior edge sampled cursor)
                (s03-idle-cache-matches-reference-p cached prior ram))
    (s03-idle-cache-matches-reference-p cached
      (car (s03-run-active-sampler-command-history pins prior edge rom sampled cursor)) ram))
  :hints (("Goal"
           :induct (s03-run-active-sampler-command-history pins prior edge rom sampled cursor)
           :in-theory (union-theories '(s03-run-active-sampler-command-history
                                        (:induction s03-run-active-sampler-command-history)
                                        acl2::s03-reference-service-prefix-is-released-and-uncancelled-p
                                        acl2::tp-pins-p endp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-the-singleton-preterminal-command-history-keeps-the-physical-cache-and-the-active-state
                            (pin (car pins)))
                 (:instance s03-the-first-pin-and-tail-of-a-short-active-sampler-history-fit-the-budget
                            (left (s03-saved-local-sampler-clock-budget (s03-service-sampler-state prior)))))
           :do-not-induct t)))
