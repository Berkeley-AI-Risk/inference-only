(in-package "SV")
(include-book "source-pre-head-saved-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-state-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-six-head-clock-contacts-are-the-corresponding-projections-of-the-ten-working-contacts
  (let ((work (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)))
    (equal (s03-measured-paths *s03-head-cursor-paths* pre)
           (list (car work) (nth 2 work) (nth 3 work)
                 (nth 4 work) (nth 5 work) (nth 6 work))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths nth) (svex-env-lookup))))))

(defthmd s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
  (let ((working (s03-pre-head-saved-cursor prior)))
    (equal (s03-head-saved-cursor prior)
           (list (car working) (nth 2 working) (nth 3 working)
                 (nth 4 working) (nth 5 working) (nth 6 working))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins nil) (common nil))
                 (:instance stories260k-fit03-observed-head-cursor-reads-the-saved-state-before-and-after-the-edge
                            (pins nil) (common nil))
                 (:instance s03-the-six-head-clock-contacts-are-the-corresponding-projections-of-the-ten-working-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior nil nil))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(defthm stories260k-fit03-the-final-normalization-handoff-starts-the-head-at-row-zero-with-no-saved-fault
  (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 98 0 0 0 0 0 pos pos))
    (and (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
         (equal (s03-core-saved-fault prior) 0)))
  :hints (("Goal"
           :use (s03-the-physical-head-cursor-is-the-six-clock-fields-of-the-saved-working-cursor
                 s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words)
           :in-theory (union-theories '(nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
