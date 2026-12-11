(in-package "SV")
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-launch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-parked-during-sampling"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-score-order"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-live-intake-port-is-defined-by-the-physical-reset-busy-cancel-and-fault-contacts
  (s03-pre-probe-cut-p *s03-core-park-live-inputs* *s03-core-park-live-paths*
                       '(("core" . "live")) *s03-core-park-live-form*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-released-started-core-cursor-supplies-the-measured-tape-intake-controls
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       (pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-physical-core-launch-cursor prior) (list 1 0 0 0 0 0 position last-pos 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre))
      (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 0 position))))
  :hints (("Goal"
           :use (s03-the-live-intake-port-is-defined-by-the-physical-reset-busy-cancel-and-fault-contacts
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-park-live-inputs*) (inputs *s03-core-park-live-paths*)
                            (outputs '(("core" . "live"))) (expressions *s03-core-park-live-form*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-launch-cursor-paths*) (common (s260-source-configuration)))
                 (:instance s03-measured-head-fault-is-the-saved-flag-on-the-pre-edge
                            (common (s260-source-configuration))))
           :in-theory (e/d (s03-physical-core-launch-cursor s03-head-reset-released-and-not-cancelled-p
                            s03-head-contact s03-measured-paths (:e s03-contact-saved-state-check-p)
                            (:e svexlist-eval) (:e pairlis$) (:e svex-eval)
                            svexlist-eval svex-eval svex-var->name svex-kind svex-env-lookup-of-cons-split
                            svex-apply svex-call->fn svex-call->args)
                           (s03-work-edge s03-source-edge-environment svex-env-lookup
                            s03-work-low-equations))))))

(defthm stories260k-fit03-a-released-source-core-at-the-launched-position-fetches-its-first-logical-token
  (b* (((mv next pre &) (s03-trained-work-edge prior pins))
       (ports (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" ports))
       (slot (svex-env-lookup "slot" ports)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (s03-physical-core-launch-cursor prior) (list 1 0 0 0 0 0 position last-pos 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-head-reset-released-and-not-cancelled-p pre)
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (unsigned-byte-p 7 position) (< position (len tape))
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (equal (s03-saved-tape-fetch next) (nth position tape))))
  :hints (("Goal"
           :use (s03-released-started-core-cursor-supplies-the-measured-tape-intake-controls
                 stories260k-fit03-the-live-pc-zero-intake-clock-fetches-the-current-position-from-the-physical-tape)
           :in-theory (union-theories '(s03-trained-work-edge) (theory 'minimal-theory))))
  :rule-classes nil)
