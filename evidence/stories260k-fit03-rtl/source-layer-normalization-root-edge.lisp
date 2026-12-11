(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-root-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-root-handshake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-issue-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-layer-normalization-scalar-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-layer-root-instructions-select-the-physical-square-root-engine
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (member-equal pc '(5 62)))
    (equal (car (s14-progress-decode pc pos)) 11))
  :rule-classes nil))

(local (defthmd s03-the-layer-root-scalar-fetch-contacts-are-the-three-measured-clock-fields
  (implies (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane column live store))
    (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(defthmd s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 7 age)
           (equal (s03-head-contact "pc" pre) pc)
           (equal (s03-head-contact "rst_n" pre) 1)
           (equal (s03-head-contact "op" pre) 11)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 11))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1)))))
  :hints (("Goal"
           :use (s03-the-two-layer-root-instructions-select-the-physical-square-root-engine
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (i 0) (j 0) (k 0))
                 (:instance s03-the-layer-root-scalar-fetch-contacts-are-the-three-measured-clock-fields
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (lane 0) (column 0) (live 1) (store (if (equal age 127) 1 0))))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons member-equal
                                          (:e zp) (:e binary-+) (:e equal) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t)))

(local (defthmd s03-the-layer-root-radicand-fits-the-scalar-and-survives-issue-sign-extension
  (implies (unsigned-byte-p 45 radicand)
    (and (unsigned-byte-p 48 radicand)
         (equal (4vec-concat 45 (s03-normalization-sign-extend-to-issue 48 radicand) 0) radicand)))
  :hints (("Goal"
           :in-theory (enable s03-normalization-sign-extend-to-issue
                              unsigned-byte-p signed-byte-p integer-range-p
                              4vec-sign-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity acl2::logext-identity)))))

(local (defthmd s03-the-layer-root-latch-and-first-operand-project-the-physical-saved-words
  (and (equal (car (s03-measured-paths (s260-operand-outputs) pre)) (s03-head-contact "arg0" pre))
       (equal (nth 1 (list (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
                           (s03-head-contact "a_operand" pre)))
              (s03-head-contact "den_operand" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(local (defthmd s03-the-next-defined-root-clock-is-past-the-initial-fetch-age
  (implies (unsigned-byte-p 7 age) (not (equal (+ 1 age) 0)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-idle-root-domain-carries-a-defined-45-bit-radicand
  (implies (s14-root-idle-inputsp iter shift remn root value fault radicand)
    (unsigned-byte-p 45 radicand))
  :hints (("Goal" :in-theory (enable s14-root-idle-inputsp)))))

(local (defthmd s03-a-layer-root-radicand-is-captured-and-supplied-at-the-physical-issue-port
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (member-equal pc '(5 62)) (unsigned-byte-p 7 age) (unsigned-byte-p 45 radicand)
                  (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age 1))
                  (s03-final-root-scalar-input-matches-p age prior radicand))
      (and (s03-final-root-scalar-input-matches-p (1+ age) next radicand)
           (implies (equal age 2) (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) radicand)))))
  :hints (("Goal"
           :use (s03-the-layer-root-radicand-fits-the-scalar-and-survives-issue-sign-extension
                 s03-the-next-defined-root-clock-is-past-the-initial-fetch-age
                 (:instance s03-the-layer-root-latch-and-first-operand-project-the-physical-saved-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-final-normalization-measured-operands-are-the-actual-saved-latches (pins pin))
                 (:instance stories260k-fit03-a-layer-normalization-clock-latches-the-selected-defined-scalar-only-at-intake (pins pin))
                 (:instance stories260k-fit03-layer-square-bias-root-and-gain-issue-ports-carry-the-physical-signed-operands
                            (env (s03-source-edge-environment prior pin common))))
           :cases ((equal age 0) (equal age 2))
           :in-theory (set-difference-theories
                        (union-theories '(s03-final-root-scalar-input-matches-p s03-final-normalization-port-argument-words
                                          (:e s03-layer-normalization-argument-role) member-equal nth car-cons cdr-cons
                                          (:e zp) (:e binary-+) (:e equal) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-the-physical-layer-root-clock-advances-the-engine-and-keeps-the-fault-contacts-quiet
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (s03-final-root-scalar-input-matches-p (1+ age) next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) radicand cold)))))
  :hints (("Goal"
           :use (s03-the-idle-root-domain-carries-a-defined-45-bit-radicand
                 s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches
                 s03-a-layer-root-radicand-is-captured-and-supplied-at-the-physical-issue-port
                 (:instance stories260k-fit03-a-released-root-step-advances-the-mathematical-slot-with-only-the-issue-operand-fixed
                            (pins pin) (rad radicand))
                 (:instance stories260k-fit03-the-canonical-physical-root-is-ready-at-issue-and-valid-without-fault-at-retirement
                            (pins pin) (rad radicand))
                 (:instance s03-the-final-root-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
                            (env (s03-source-edge-environment prior pin common))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-a-nonfaulting-unfinished-progress-row-has-a-valid-successor
  (b* (((list control next) (s14-progress-row cursor status)))
    (implies (and (s14-progress-preserved cursor status)
                  (equal (nth 4 control) 0) (equal (nth 5 control) 0) (equal (nth 6 control) 0))
      (s14-progress-domain next)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-preserved car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-layer-root-clock-follows-the-physical-engine-and-reference-cursor
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age 0 0 0 ell pos limit))
       (end (cadr (s14-progress-row cursor 91)))
       (cold (s14-root-cold iter shift remn root value fault)))
    (implies (and (member-equal pc '(5 62)) (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s14-root-idle-inputsp iter shift remn root value fault radicand)
                  (s03-final-root-scalar-input-matches-p age prior radicand)
                  (equal (s03-iterative-engine-saved :root prior) (s14-root-slot-state age radicand cold)))
      (and (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-final-root-scalar-input-matches-p (1+ age) next radicand)
           (equal (s03-iterative-engine-saved :root next) (s14-root-slot-state (1+ age) radicand cold)))))
  :hints (("Goal"
           :use (s03-a-released-physical-layer-root-edge-supplies-the-engine-controls-and-scalar-fetches
                 s03-the-physical-layer-root-clock-advances-the-engine-and-keeps-the-fault-contacts-quiet
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (pins pin))
                 (:instance s03-a-nonfaulting-unfinished-progress-row-has-a-valid-successor
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)) (status 91))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age 0 0 0 ell pos limit)))
                 (:instance s14-no-stall-on-a-nonfaulting-running-clock (i 0) (j 0) (k 0) (status 91)))
           :in-theory (set-difference-theories
                        (union-theories '(member-equal len true-listp nth car-cons cdr-cons
                                          (:e unsigned-byte-p)
                                          (:e zp) (:e binary-+) (:e equal) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
