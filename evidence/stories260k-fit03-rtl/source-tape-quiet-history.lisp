(in-package "SV")
(include-book "source-tape-prefix-refinement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-result-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-measured-no-tape-write-clock-p (pins prior)
  (b* (((mv & pre &) (s03-trained-work-edge prior pins))
       (cut (s03-terminal-tape-cut-inputs pre))
       (ports (s03-measured-tape-primitive-inputs pre))
       (read (svex-env-lookup "re" ports)))
    (and (bitp (car pins)) (bitp (cadr pins))
         (equal (svex-env-lookup "done" cut) 0)
         (equal (svex-env-lookup "append_ok" cut) 0)
         (bitp read)
         (implies (equal read 1) (unsigned-byte-p 7 (svex-env-lookup "pos" ports))))))

(local (defthmd s03-a-tape-observation-clock-and-configured-state-step-save-the-same-next-state
  (equal (mv-nth 0 (s03-trained-work-edge prior pins))
         (mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration))))
  :hints (("Goal"
           :use ((:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-configured-source-edge)
                                      (theory 'minimal-theory))))))

(defthmd s03-an-observed-no-write-clock-retains-the-saved-logical-tape
  (implies (and (s03-measured-no-tape-write-clock-p pins prior)
                (s03-saved-tape-matches-logical-tape-p tape prior)
                (true-listp tape) (<= (len tape) 128))
    (s03-saved-tape-matches-logical-tape-p tape
      (mv-nth 0 (s03-configured-source-edge prior pins (s260-source-configuration)))))
  :hints (("Goal"
           :use (s03-a-tape-observation-clock-and-configured-state-step-save-the-same-next-state
                 stories260k-fit03-a-measured-nonterminal-append-maintains-the-logical-tape-prefix-in-the-physical-ram)
           :in-theory (union-theories '(s03-measured-no-tape-write-clock-p (:e bitp) (:e equal))
                                      (theory 'minimal-theory)))))

(defun s03-measured-no-tape-write-history-p (history prior)
  (if (endp history) t
    (b* ((pins (car history))
         ((mv next & &) (s03-configured-source-edge prior pins (s260-source-configuration))))
      (and (s03-measured-no-tape-write-clock-p pins prior)
           (s03-measured-no-tape-write-history-p (cdr history) next)))))

(defthm stories260k-fit03-a-history-of-measured-nonwrite-clocks-retains-the-complete-logical-tape
  (implies (and (s03-measured-no-tape-write-history-p history prior)
                (s03-saved-tape-matches-logical-tape-p tape prior)
                (true-listp tape) (<= (len tape) 128))
    (s03-saved-tape-matches-logical-tape-p tape
      (s03-service-state-after-pins history prior (s260-source-configuration))))
  :hints (("Goal"
           :induct (s03-measured-no-tape-write-history-p history prior)
           :in-theory (union-theories '(s03-measured-no-tape-write-history-p s03-service-state-after-pins
                                        endp atom car-cons cdr-cons (:e zp) (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s03-an-observed-no-write-clock-retains-the-saved-logical-tape (pins (car history))))))
  :rule-classes nil)
