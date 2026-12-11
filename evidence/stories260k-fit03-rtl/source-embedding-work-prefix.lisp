(in-package "SV")
(include-book "source-embedding-clock-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-uncancelled-core-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-two-released-opening-clocks-drive-the-measured-fetches-and-reach-issue
  (b* (((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       (entry (list 1 0 pc 0 lane 0 0 0 pos limit))
       (issue (list 1 0 pc 2 lane 0 0 0 pos limit)))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0))
      (and (unsigned-byte-p 6 lane)
           (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* fetch) (list 1 0 pc pos))
           (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* waiting) (list 1 1 pc pos))
           (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) fetch) (list pc 0 1))
           (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) waiting) (list pc 1 1))
           (equal (s03-head-contact "ii" waiting) lane)
           (equal (s03-pre-head-saved-cursor after-wait) issue) (s14-progress-domain issue))))
  :hints (("Goal"
           :use ((:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 0) (pins fetch-pin))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 1) (pins wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-embedding-cursor-successor (:e <) (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t)))

(local (defun s03-follow-the-opening-hold-clocks (pins prior common age)
  (if (endp pins) (list prior age)
    (b* (((mv next & &) (s03-configured-source-edge prior (car pins) common)))
      (s03-follow-the-opening-hold-clocks (cdr pins) next common (1+ age))))))

(local (defthm s03-an-opening-hold-prefix-has-room-for-one-shared-clock
  (implies (and (consp pins) (natp age) (< 2 age) (<= (+ age (len pins)) 7))
    (and (< age 7) (not (equal age 2)) (natp (1+ age)) (< 2 (1+ age))
         (<= (+ (1+ age) (len (cdr pins))) 7)
         (equal (+ (1+ age) (len (cdr pins))) (+ age (len pins)))))
  :hints (("Goal" :in-theory (enable len)))
  :rule-classes nil))

(defthmd s03-a-released-opening-hold-prefix-preserves-the-simple-result-and-reaches-its-exact-age
  (b* ((entry (list 1 0 pc age lane 0 0 0 pos limit))
       (end (list 1 0 pc (+ age (len pins)) lane 0 0 0 pos limit))
       (next (s03-service-state-after-pins pins prior common)))
    (implies (and (unsigned-byte-p 1 pc) (natp age) (< 2 age) (<= (+ age (len pins)) 7)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (unsigned-byte-p 64 (s03-saved-simple-alu-word prior)))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (s03-saved-simple-alu-word next) (s03-saved-simple-alu-word prior)))))
  :hints (("Goal"
           :induct (s03-follow-the-opening-hold-clocks pins prior common age)
           :in-theory (union-theories '((:induction s03-follow-the-opening-hold-clocks)
                                        len endp natp acl2::fix acl2::unicity-of-0 acl2::commutativity-of-+
                                        (:e <) (:e binary-+) (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-an-opening-hold-prefix-has-room-for-one-shared-clock
                 s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (pins (car pins)))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pins (car pins)))
                 (:instance s03-the-configured-clock-with-no-measured-issue-preserves-the-defined-simple-residue
                            (pins (car pins))))
           :in-theory (union-theories '(s03-embedding-cursor-successor endp len natp acl2::fix
                                        (:e equal) (:e <) (:e binary-+))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :expand ((s03-service-state-after-pins pins prior common)))))
