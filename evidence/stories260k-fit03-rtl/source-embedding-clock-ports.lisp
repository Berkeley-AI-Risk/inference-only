(in-package "SV")
(include-book "source-embedding-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-opening-contact-groups-project-age-coordinate-issue-and-store
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age lane 0 0 0 pos limit))
                (equal (s03-head-contact "op" pre) pc)
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1)))
    (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 pc))
         (equal (s03-measured-paths *s03-head-mac-gate-outputs* pre)
                (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)))
         (equal (s03-measured-paths '(("core" . "store")) pre) (list (s03-head-contact "store" pre)))
         (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                (list pc age lane 0 1 (s03-head-contact "store" pre)))
         (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre) (list pc age 1))
         (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 age pc pos))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-the-opening-pc-and-age-have-the-clock-gate-widths
  (implies (and (unsigned-byte-p 1 pc) (unsigned-byte-p 3 age))
    (and (unsigned-byte-p 4 pc) (unsigned-byte-p 7 age)
         (not (member-equal pc '(5 6 7))) (not (member-equal pc '(9 11)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthmd s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (entry (list 1 0 pc age lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor pc age lane pos limit))
       (store (if (equal age 7) 1 0)))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 6 lane) (unsigned-byte-p 3 age)
           (equal (s03-head-contact "pc" pre) pc) (equal (s03-head-contact "op" pre) pc)
           (equal (s03-head-contact "ii" pre) lane)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) 0) (equal (s03-head-contact "store" pre) store)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane 0 1 store))
           (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre) (list pc age 1))
           (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 age pc pos))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-opening-pc-and-age-have-the-clock-gate-widths
                 stories260k-fit03-a-released-copy-or-embedding-clock-decodes-its-opening-operation-and-advances-the-physical-cursor
                 (:instance s03-the-opening-contact-groups-project-age-coordinate-issue-and-store
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (env (s03-source-edge-environment prior pins common)) (op pc))
                 (:instance stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
                            (env (s03-source-edge-environment prior pins common)) (op pc))
                 (:instance stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit
                            (env (s03-source-edge-environment prior pins common)) (op pc)))
           :in-theory (set-difference-theories
                        (union-theories '(cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t)))
