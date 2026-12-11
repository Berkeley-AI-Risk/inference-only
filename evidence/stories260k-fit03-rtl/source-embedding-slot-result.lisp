(in-package "SV")
(include-book "source-embedding-work-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-simple-alu"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-five-opening-work-pins-have-one-issue-and-four-holds
  (implies (equal (len pins) 5)
    (and (consp pins) (equal (len (cdr pins)) 4)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len) :do-not-induct t))))

(local (defthmd s03-the-simple-result-output-is-the-physical-result-contact
  (equal (s03-measured-paths (s260-pipeline-outputs :result) pre) (list (s03-head-contact "result" pre)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact (:e s260-pipeline-outputs))))))

(local (defthmd s03-either-opening-op-selects-the-registered-simple-value-at-retirement
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (word (s03-saved-simple-alu-word prior)))
    (implies (and (unsigned-byte-p 1 pc) (equal (s03-head-contact "op" pre) pc)
                  (unsigned-byte-p 64 word))
      (equal (s03-head-contact "result" pre) word)))
  :hints (("Goal"
           :use (s03-the-pre-edge-simple-port-is-the-actual-saved-word
                 (:instance s03-the-simple-result-output-is-the-physical-result-contact
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-opening-simple-issue-and-result-mux-read-their-measured-input-groups
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-measured-pre-head-simple-result-selects-the-saved-alu-word
                            (code pc)
                            (mac (s03-head-contact "mac_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (quotient (s03-head-contact "quotient" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (root (s03-head-contact "root_value" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) member-equal (:e equal)
                                        (:e <) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-five-released-opening-work-clocks-deliver-the-issued-word-to-the-measured-retirement
  (b* ((entry (list 1 0 pc 2 lane 0 0 0 pos limit))
       (expected (s03-embedding-cursor-successor pc 7 lane pos limit))
       (after-issue (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car work) common))))
       (before-retire (s03-service-state-after-pins work prior common))
       ((mv next retire &) (s03-work-edge (s03-source-edge-environment before-retire retire-pin common))))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (len work) 5) (s03-released-uncancelled-core-pin-prefix-p work prior common)
                  (unsigned-byte-p 64 word) (equal (s03-saved-simple-alu-word after-issue) word)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retire) 0))
      (and (equal (s03-head-contact "pc" retire) pc) (equal (s03-head-contact "store" retire) 1)
           (equal (s03-head-contact "result" retire) word)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* retire) (list pc 7 lane 0 1 1))
           (equal (s03-pre-head-saved-cursor next) expected) (s14-progress-domain expected))))
  :hints (("Goal"
           :use ((:instance s03-five-opening-work-pins-have-one-issue-and-four-holds (pins work))
                 (:instance s03-a-nonempty-uncancelled-source-prefix-provides-the-first-measured-pin-and-successor (pins work))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 2) (pins (car work)))
                 (:instance s03-a-released-opening-hold-prefix-preserves-the-simple-result-and-reaches-its-exact-age
                            (age 3) (pins (cdr work))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior (car work) common)))))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 7) (pins retire-pin) (prior (s03-service-state-after-pins work prior common)))
                 (:instance s03-either-opening-op-selects-the-registered-simple-value-at-retirement
                            (pins retire-pin) (prior (s03-service-state-after-pins work prior common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-embedding-cursor-successor (:e natp) (:e <) (:e equal) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t)))
