(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-reference-final-normalization-decoder-has-eight-fixed-opcodes
  (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (let ((op (nth 0 (s14-progress-decode pc pos))))
      (and (unsigned-byte-p 4 op)
           (iff (member-equal op '(9 11)) (member-equal pc '(93 96))))))
  :rule-classes nil))

(local (defthmd s03-the-cursor-and-decoder-observations-give-the-live-and-retirement-cuts
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age lane 0 0 0 pos pos))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decode)
                (equal (s03-head-contact "rst_n" pre) 1)
                (equal (s03-head-contact "cancel" pre) 0))
    (and (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age (nth 0 decode)))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact)
                           (svex-env-lookup))))))

(local (defthmd s03-the-normalization-memory-cut-reads-the-saved-lane-and-store
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age lane 0 0 0 pos pos))
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1))
                (equal (s03-measured-paths '(("core" . "store")) pre) (list store)))
    (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
           (list pc age lane 0 1 store)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-the-saved-normalization-cursor-carries-the-measured-decoder-address
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age lane 0 0 0 pos pos))
    (and (equal (svex-env-lookup (make-svar :name '("core" . "pc")) pre) pc)
         (equal (svex-env-lookup (make-svar :name '("core" . "pos")) pre) pos)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(defthm stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (retire (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc age lane 0 0 0 pos pos))
                  (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98)
                  (unsigned-byte-p 7 pos) (unsigned-byte-p 7 age)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
             (list pc age lane 0 1 retire))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-reference-final-normalization-decoder-has-eight-fixed-opcodes
                 (:instance stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-saved-normalization-cursor-carries-the-measured-decoder-address
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-cursor-and-decoder-observations-give-the-live-and-retirement-cuts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (decode (s14-progress-decode pc pos)))
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (env (s03-source-edge-environment prior pins common)) (op (nth 0 (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit
                            (env (s03-source-edge-environment prior pins common)) (op (nth 0 (s14-progress-decode pc pos))))
                 (:instance s03-the-normalization-memory-cut-reads-the-saved-lane-and-store
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (store (if (equal age (if (member-equal pc '(93 96)) 127 7)) 1 0))))
           :in-theory (union-theories '(nth default-car (:e zp) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
