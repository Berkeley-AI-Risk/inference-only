(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-memory-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-pre-head-decoder-has-a-four-bit-opcode-and-a-binary-weight-multiplier-mode
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (and (unsigned-byte-p 4 (car (s14-progress-decode pc pos)))
         (bitp (nth 6 (s14-progress-decode pc pos)))))
  :rule-classes nil))

(local (defthmd s03-the-pre-head-sample-exposes-the-cursor-and-reference-decoder-ports
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age i j k ell pos limit))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decoded)
                (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
    (and (equal (s03-head-contact "pc" pre) pc) (equal (s03-head-contact "pos" pre) pos)
         (equal (s03-head-contact "op" pre) (car decoded))
         (equal (s03-head-contact "use_w10" pre) (nth 6 decoded))
         (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age (car decoded)))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact nth) (svex-env-lookup))))))

(local (defthmd s03-the-pre-head-issue-store-and-memory-pins-project-the-saved-coordinate
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc age i j k ell pos limit))
                (equal (s03-head-contact "op" pre) op)
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1)))
    (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 op))
         (equal (s03-measured-paths *s03-head-mac-gate-outputs* pre)
                (list (s03-head-contact "issue" pre) (s03-head-contact "multiply" pre)))
         (equal (s03-measured-paths '(("core" . "store")) pre) (list (s03-head-contact "store" pre)))
         (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                (list pc age i j 1 (s03-head-contact "store" pre)))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-the-pre-head-address-contacts-read-the-saved-program-counter-and-token-position
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc age i j k ell pos limit))
    (and (equal (svex-env-lookup (make-svar :name '("core" . "pc")) pre) pc)
         (equal (svex-env-lookup (make-svar :name '("core" . "pos")) pre) pos)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-a-fast-clock-projects-literal-list-coordinates-without-expanding-other-lists
  (equal (nth n (cons first rest)) (if (zp n) first (nth (1- n) rest)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-active-fast-clock-gates-determine-the-physical-issue-multiply-and-store-bits
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 4 op)
                  (not (member-equal op '(9 11)))
                  (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op))
                  (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                         (list 1 0 pc age i j k ell pos limit))
                  (equal (s03-head-contact "op" pre) op))
      (and (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) (if (member-equal op '(5 6 7)) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                  (list pc age i j 1 (if (equal age 7) 1 0))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                 (:instance s03-the-pre-head-issue-store-and-memory-pins-project-the-saved-coordinate
                            (pre (mv-nth 1 (s03-work-edge env))))
                 stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
                 stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit)
           :in-theory (union-theories '(member-equal cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (op (car (s14-progress-decode pc pos)))
       (retire (if (equal age 7) 1 0)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal op '(2 9 11)))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "op" pre) op)
           (equal (s03-head-contact "use_w10" pre) (nth 6 (s14-progress-decode pc pos)))
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) (if (member-equal op '(5 6 7)) 1 0))
           (equal (s03-head-contact "store" pre) retire)
           (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age i j 1 retire))
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (list 1 0 pc age i j k ell pos limit)))
                 s03-the-pre-head-decoder-has-a-four-bit-opcode-and-a-binary-weight-multiplier-mode
                 (:instance s03-the-pre-head-address-contacts-read-the-saved-program-counter-and-token-position
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-pre-head-sample-exposes-the-cursor-and-reference-decoder-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (decoded (s14-progress-decode pc pos)))
                 (:instance s03-the-active-fast-clock-gates-determine-the-physical-issue-multiply-and-store-bits
                            (env (s03-source-edge-environment prior pins common)) (op (car (s14-progress-decode pc pos))))
                 (:instance stories260k-fit03-a-fast-opcode-other-than-the-exponential-lut-cannot-raise-an-engine-fault
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-a-fast-clock-projects-literal-list-coordinates-without-expanding-other-lists
                                          len true-listp member-equal car-cons cdr-cons (:e len) (:e true-listp)
                                          (:e zp) (:e binary-+) (:e equal) (:e bitp) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-a-released-pre-head-fast-edge-advances-the-saved-cursor-without-engine-fault-premises
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (row (s14-progress-row cursor 91))
       (op (car (s14-progress-decode pc pos))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal op '(2 9 11)))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-pre-head-saved-cursor next) (cadr row))
           (s14-progress-domain (cadr row)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 stories260k-fit03-a-released-pre-head-fast-edge-uses-the-reference-opcode-and-actual-memory-and-issue-contacts
                 stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance s14-no-stall-on-a-nonfaulting-running-clock (status 91)))
           :in-theory (set-difference-theories
                        (union-theories '(s14-progress-preserved s03-a-fast-clock-projects-literal-list-coordinates-without-expanding-other-lists
                                          len true-listp car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e unsigned-byte-p) (:e bitp) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
