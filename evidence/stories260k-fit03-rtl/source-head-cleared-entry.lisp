(in-package "SV")
(include-book "source-head-clear-phase"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(local (defthmd s03-the-zero-row-clear-phase-fits-before-the-first-mac
  (and (s03-head-live-cursor-p '(1 98 0 0 0 0))
       (<= 4096 (s03-head-clocks-left '(1 98 0 0 0 0))))
  :hints (("Goal"
           :use ((:instance s03-head-slot-entry-has-at-least-eight-clocks-left
                            (pc 98) (row 0) (column 0)))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e <)) (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-first-4096-released-head-clocks-produce-the-cleared-mac-entry
  (b* ((clear (take 4096 head))
       (entry (s03-service-state-after-pins clear prior common)))
    (implies (and (equal (s03-head-saved-cursor prior) '(1 98 0 0 0 0))
                  (equal (s03-core-saved-fault prior) 0)
                  (true-listp head) (equal (len head) 266240)
                  (mv-nth 2 (s03-run-measured-head-score-clocks head prior common))
                  (unsigned-byte-p 9 row) (unsigned-byte-p 6 lane))
      (and (equal (s03-head-saved-cursor entry) '(1 99 0 0 0 0))
           (equal (s03-core-saved-fault entry) 0)
           (equal (s03-physical-logit-row row entry) 0)
           (equal (s03-physical-final-normalization-word lane entry)
                  (s03-physical-final-normalization-word lane prior))
           (mv-nth 2 (s03-run-measured-head-score-clocks (nthcdr 4096 head) entry common)))))
  :hints (("Goal"
           :use (s03-the-zero-row-clear-phase-fits-before-the-first-mac
                 (:instance acl2::append-of-take-and-nthcdr (n 4096) (x head))
                 (:instance acl2::len-of-take (acl2::n 4096) (acl2::xs head))
                 (:instance stories260k-fit03-a-released-head-history-splits-at-any-prefix-within-the-cursor-budget
                            (a (take 4096 head)) (b (nthcdr 4096 head)))
                 (:instance stories260k-fit03-the-released-logit-clear-phase-zeroes-every-remaining-row-and-frames-the-final-normalization
                            (pins (take 4096 head)) (count 512) (row 0) (probe row)))
           :in-theory (union-theories '((:type-prescription take) unsigned-byte-p integer-range-p (:e posp) (:e natp) (:e nfix) (:e unsigned-byte-p)
                                        (:e <) (:e equal) (:e binary-+) (:e binary-*))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
