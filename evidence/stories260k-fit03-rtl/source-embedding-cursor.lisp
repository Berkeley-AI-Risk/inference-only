(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-issue-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-embedding-cursor-successor (pc age lane pos limit)
  (cond ((< age 7) (list 1 0 pc (1+ age) lane 0 0 0 pos limit))
        ((equal pc 0) (list 1 0 1 0 0 0 0 0 pos limit))
        ((< lane 63) (list 1 0 1 0 (1+ lane) 0 0 0 pos limit))
        (t (list 1 0 2 0 0 0 0 0 pos limit))))

(local (fgl::def-fgl-thm s03-the-reference-controller-follows-the-opening-copy-and-embedding-schedule
  (let ((cursor (list 1 0 pc age lane 0 0 0 pos limit)))
    (implies (and (unsigned-byte-p 1 pc) (unsigned-byte-p 7 age) (unsigned-byte-p 10 lane)
                  (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit) (s14-progress-domain cursor))
      (let ((next (s03-embedding-cursor-successor pc age lane pos limit)))
        (and (equal (car (s14-progress-decode pc pos)) pc)
             (unsigned-byte-p 6 lane) (unsigned-byte-p 3 age)
             (equal (cadr (s14-progress-row cursor 91)) next)
             (s14-progress-domain next)))))
  :rule-classes nil))

(local (defthmd s03-the-opening-cursor-and-decode-identify-the-measured-clock-controls
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age lane 0 0 0 pos limit))
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decoded)
                (equal (car decoded) pc) (equal (s03-head-contact "rst_n" pre) 1)
                (equal (s03-head-contact "cancel" pre) 0))
    (and (equal (s03-head-contact "pc" pre) pc)
         (equal (s03-head-contact "op" pre) pc)
         (equal (s03-head-contact "ii" pre) lane)
         (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
         (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age pc))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(local (defthmd s03-the-pre-edge-opening-coordinates-read-the-saved-addresses
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) (list 1 0 pc age lane 0 0 0 pos limit))
    (and (equal (svex-env-lookup (make-svar :name '("core" . "pc")) pre) pc)
         (equal (svex-env-lookup (make-svar :name '("core" . "pos")) pre) pos)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths) (svex-env-lookup))))))

(local (defthmd s03-the-two-opening-opcodes-have-no-engine-fault-checks
  (let ((op (svex-env-lookup "op" inputs)))
    (implies (unsigned-byte-p 1 op)
      (equal (svexlist-eval *s03-head-fault-equations* inputs) '(0 0))))
  :hints (("Goal" :cases ((equal (svex-env-lookup "op" inputs) 0))
           :use ((:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*) (bindings '(("op" . 0))) (env inputs))
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*) (bindings '(("op" . 1))) (env inputs)))
           :in-theory (union-theories '(s260-binding-agrees-p unsigned-byte-p integer-range-p
                                        (:e s260-specialize-expressions) (:e svar-p) (:e expt) (:e <)
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-opening-core-fault-input-environment-contains-the-actual-opcode
  (equal (svex-env-lookup "op"
            (pairlis$ *s03-head-fault-dependencies* (s03-measured-paths *s03-head-fault-input-paths* pre)))
         (s03-head-contact "op" pre))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact svex-env-lookup svex-env-fix)))))

(local (defthmd s03-copy-or-embedding-is-quiet-for-any-inactive-engine-state
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (unsigned-byte-p 1 (s03-head-contact "op" pre))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 (:instance s03-the-opening-core-fault-input-environment-contains-the-actual-opcode
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-two-opening-opcodes-have-no-engine-fault-checks
                            (inputs (pairlis$ *s03-head-fault-dependencies*
                                      (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-released-copy-or-embedding-clock-decodes-its-opening-operation-and-advances-the-physical-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (list 1 0 pc age lane 0 0 0 pos limit))
       (end (s03-embedding-cursor-successor pc age lane pos limit)))
    (implies (and (unsigned-byte-p 1 pc) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 6 lane) (unsigned-byte-p 3 age)
           (equal (s03-head-contact "pc" pre) pc) (equal (s03-head-contact "op" pre) pc)
           (equal (s03-head-contact "ii" pre) lane)
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age pc))
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos limit)))
                 s03-the-reference-controller-follows-the-opening-copy-and-embedding-schedule
                 (:instance stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-pre-edge-opening-coordinates-read-the-saved-addresses
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-opening-cursor-and-decode-identify-the-measured-clock-controls
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (decoded (s14-progress-decode pc pos)))
                 (:instance s03-copy-or-embedding-is-quiet-for-any-inactive-engine-state
                            (env (s03-source-edge-environment prior pins common)))
                 stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor)
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+)
                                          (:e equal) (:e <) (:e bitp)
                                          unsigned-byte-p integer-range-p (:e expt))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
