(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-every-pre-head-decoded-operation-fits-the-physical-opcode-port
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (unsigned-byte-p 4 (car (s14-progress-decode pc pos))))
  :rule-classes nil))

(local (defthmd s03-the-measured-cursor-addresses-the-pre-head-decoder
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age i j k ell pos limit))
    (and (equal (svex-env-lookup (make-svar :name '("core" . "pc")) pre) pc)
         (equal (svex-env-lookup (make-svar :name '("core" . "pos")) pre) pos)
         (equal (s03-head-contact "pc" pre) pc)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-the-measured-pre-head-decoder-and-cursor-project-the-live-and-age-cuts
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age i j k ell pos limit))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decode)
                (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
    (and (equal (s03-head-contact "op" pre) (car decode))
         (equal (s03-head-contact "use_w10" pre) (nth 6 decode))
         (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age (car decode)))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact nth) (svex-env-lookup))))))

(local (defthmd s03-the-live-pre-head-cursor-projects-the-physical-issue-store-and-memory-cuts
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age i j k ell pos limit))
                (equal (s03-head-contact "op" pre) op)
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1)))
    (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 op))
         (equal (s03-measured-paths *s03-head-mac-gate-outputs* pre)
                (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)))
         (equal (s03-measured-paths '(("core" . "store")) pre) (list (s03-head-contact "store" pre)))
         (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                (list pc age i j 1 (s03-head-contact "store" pre)))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-a-pre-head-execution-port-projects-a-literal-cursor-coordinate
  (equal (nth n (cons first rest)) (if (zp n) first (nth (1- n) rest)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthm stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (s14-progress-decode pc pos))
       (op (car decoded))
       (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "rst_n" pre) 1)
           (unsigned-byte-p 7 age) (unsigned-byte-p 4 op)
           (equal (s03-head-contact "op" pre) op)
           (equal (s03-head-contact "use_w10" pre) (nth 6 decoded))
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) (if (member-equal op '(5 6 7)) 1 0))
           (equal (s03-head-contact "store" pre) retire)
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op))
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age i j 1 retire)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin))
                 (:instance stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin (pins pin))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (list 1 0 pc age i j k ell pos limit)))
                 s03-every-pre-head-decoded-operation-fits-the-physical-opcode-port
                 (:instance s03-the-measured-cursor-addresses-the-pre-head-decoder
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-measured-pre-head-decoder-and-cursor-project-the-live-and-age-cuts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (decode (s14-progress-decode pc pos)))
                 (:instance s03-the-live-pre-head-cursor-projects-the-physical-issue-store-and-memory-cuts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (op (car (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (env (s03-source-edge-environment prior pin common)) (op (car (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit
                            (env (s03-source-edge-environment prior pin common)) (op (car (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
                            (env (s03-source-edge-environment prior pin common)) (op (car (s14-progress-decode pc pos)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-a-pre-head-execution-port-projects-a-literal-cursor-coordinate
                                          len true-listp car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e equal) (:e <) (:e bitp)
                                          (:e member-equal) (:e len) (:e true-listp))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
