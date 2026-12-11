(in-package "SV")
(include-book "source-final-normalization-control-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-final-normalization-opcode (pc)
  (nth (- pc 90) '(0 6 6 11 5 5 9 10)))

(local (fgl::def-fgl-thm s03-final-normalization-selects-the-eight-fixed-numerical-instructions
  (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (and (equal (nth 0 (s14-progress-decode pc pos)) (s03-final-normalization-opcode pc))
         (unsigned-byte-p 4 (s03-final-normalization-opcode pc))
         (equal (nth 6 (s14-progress-decode pc pos)) 0)))
  :rule-classes nil))

(local (defthmd s03-the-normalization-cursor-observation-identifies-the-decoder-address
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age lane 0 0 0 pos pos))
    (and (equal (s03-head-contact "pc" pre) pc)
         (equal (s03-head-contact "pos" pre) pos)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-the-final-normalization-port-groups-project-the-execution-inputs
  (implies (and (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                       (list pc age lane 0 1 retire))
                (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age lane 0 0 0 pos pos))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decode)
                (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
    (and (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age (nth 0 decode)))
         (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 (nth 0 decode)))
         (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre)
                (list pc age 1))
         (equal (s03-head-contact "store" pre) retire)
         (equal (s03-head-contact "op" pre) (nth 0 decode))
         (equal (s03-head-contact "use_w10" pre) (nth 6 decode))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-measured-normalization-issue-and-multiply-are-the-physical-contacts
  (equal (s03-measured-paths *s03-head-mac-gate-outputs* pre)
         (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthm stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (op (s03-final-normalization-opcode pc))
       (retire (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age lane 0 0 0 pos pos))
                  (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
                  (unsigned-byte-p 7 pos) (unsigned-byte-p 7 age)
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "op" pre) op)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) (if (member-equal op '(5 6 7)) 1 0))
           (equal (s03-head-contact "use_w10" pre) 0)
           (equal (s03-head-contact "store" pre) retire)
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op))
           (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre)
                  (list pc age 1)))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
                 s03-final-normalization-selects-the-eight-fixed-numerical-instructions
                 (:instance s03-the-normalization-cursor-observation-identifies-the-decoder-address
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-final-normalization-port-groups-project-the-execution-inputs
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (decode (s14-progress-decode pc pos))
                            (retire (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0)))
                 (:instance stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
                            (env (s03-source-edge-environment prior pins common)) (op (s03-final-normalization-opcode pc)))
                 (:instance s03-measured-normalization-issue-and-multiply-are-the-physical-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact nth (:e svar) (:e zp) (:e binary-+) (:e equal)
                                        (:e <) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
