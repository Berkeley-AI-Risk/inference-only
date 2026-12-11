(in-package "SV")
(include-book "source-sample-tape-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-terminal-selected-path* '(("sampler" . "selected")))

(local (defthmd s03-the-final-selected-field-is-a-checked-saved-register
  (and (s03-contact-saved-state-check-p *s03-terminal-selected-path*)
       (equal (s03-work-low-equations *s03-terminal-selected-path*)
              (list (nth 2 *s03-source-sampler-state-expressions*))))
  :hints (("Goal" :in-theory (union-theories '((:e s03-contact-saved-state-check-p) (:e s03-work-low-equations)
                                             (:e equal) (:e nth) (:e cons))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-checked-selected-field-is-the-third-sampler-word
  (equal (svexlist-eval (list (nth 2 *s03-source-sampler-state-expressions*)) env)
         (list (nth 2 (s03-service-sampler-state env))))
  :hints (("Goal" :in-theory (union-theories '(s03-service-sampler-state svexlist-eval-of-cons
                                             svexlist-eval-nil nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                            (theory 'minimal-theory))))))

(defthmd s03-finished-selected-field-is-the-observed-cdf-choice
  (b* (((mv & pre post) (s03-source-edge env))
       (inputs (s03-cdf-from-observed-registers pre))
       (winner (s03-terminal-cdf-choice inputs)))
    (implies (s03-measured-terminal-cdf-p inputs)
      (and (equal (s03-measured-paths '("winner" "done") pre) (list winner 1))
           (equal (s03-measured-paths *s03-terminal-selected-path* post) (list winner)))))
  :hints (("Goal"
           :use (stories260k-fit03-physical-sampler-crossing-updates-the-cdf-and-exposes-the-winner)
           :in-theory (union-theories '(s03-measured-terminal-cdf-p s03-terminal-cdf-choice
                                       s03-measured-paths binary-append cons-equal car-cons cdr-cons
                                       (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-the-live-terminal-winner-is-the-actual-next-saved-selected-token
  (let* ((env (s03-source-edge-environment prior pins common))
         (pre (mv-nth 1 (s03-source-edge env)))
         (next (mv-nth 0 (s03-source-edge env)))
         (inputs (s03-cdf-from-observed-registers pre)))
    (implies (s03-measured-terminal-cdf-p inputs)
      (equal (s03-measured-paths '("winner" "done") pre)
             (list (nth 2 (s03-service-sampler-state next)) 1))))
  :hints (("Goal"
           :use (s03-the-final-selected-field-is-a-checked-saved-register
                 (:instance s03-finished-selected-field-is-the-observed-cdf-choice
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-terminal-selected-path*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-terminal-selected-path*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-evaluating-the-checked-selected-field-is-the-third-sampler-word
                            (env (mv-nth 0 (s03-source-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '((:e s03-known-measured-paths-p) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
