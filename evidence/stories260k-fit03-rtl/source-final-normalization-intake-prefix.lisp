(in-package "SV")
(include-book "source-final-normalization-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthm stories260k-fit03-two-released-final-normalization-intake-clocks-reach-issue-with-the-measured-fetch-coordinates
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (entry (list 1 0 pc 0 lane 0 0 0 pos pos))
       (issue (list 1 0 pc 2 lane 0 0 0 pos pos)))
    (implies (and (member-equal pc '(90 91 92 93 94 95 96 97))
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0))
      (and (equal (s03-pre-head-saved-cursor after-wait) issue)
           (s14-progress-domain issue)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* fetch) (list pc 0 lane 0 1 0))
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* waiting) (list pc 1 lane 0 1 0))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) (list pc 0 1))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) (list pc 1 1)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-final-normalization-intake-clock-drives-the-physical-fetch-coordinates-and-advances-only-age
                            (age 0) (pins fetch-pin))
                 (:instance stories260k-fit03-a-released-final-normalization-intake-clock-drives-the-physical-fetch-coordinates-and-advances-only-age
                            (age 1) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :in-theory (union-theories '((:e member-equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
