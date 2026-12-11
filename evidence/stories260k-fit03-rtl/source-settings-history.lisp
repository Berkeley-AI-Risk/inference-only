(in-package "SV")
(include-book "source-settings-payload"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-parser-contact-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-settings-contact-paths* '("rst_n" "rx_valid" "sending" "rx_index" "opcode" "rx_byte" "pending_seed"))
(defconst *s03-settings-pending-next-equation* (nth 6 *s03-parser-register-equations*))

(defund s03-settings-captures-byte-p (rst valid sending index opcode)
  (and (equal rst 1) (equal valid 1) (equal sending 0) (equal opcode 3)
       (<= 3 index) (not (equal index 19))))

(defund s03-pending-settings-word (saved)
  (car (svexlist-eval (s03-work-low-equations '("pending_seed")) saved)))

(defund s03-settings-capture-step (inputs)
  (b* (((list rst valid sending index opcode byte old) inputs))
    (if (s03-settings-captures-byte-p rst valid sending index opcode)
        (s03-seed-capture-byte byte old)
      old)))

(defund s03-settings-cut-defined-p (inputs)
  (b* (((list rst valid sending index opcode byte old) inputs))
    (and (bitp rst) (bitp valid) (bitp sending)
         (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 byte)
         (4vec-p old) (unsigned-byte-p 128 (4vec->upper old)) (unsigned-byte-p 128 (4vec->lower old)))))

(local (fgl::def-fgl-thm s03-pending-settings-equation-captures-or-holds-with-four-state-old-data
  (implies (and (bitp rst) (bitp valid) (bitp sending)
                (unsigned-byte-p 5 index) (unsigned-byte-p 8 opcode) (unsigned-byte-p 8 byte)
                (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower))
    (let ((inputs (list rst valid sending index opcode byte (4vec upper lower))))
      (equal (svex-eval *s03-settings-pending-next-equation* (pairlis$ *s03-settings-contact-paths* inputs))
             (s03-settings-capture-step inputs))))
  :rule-classes nil))

(local (defthmd s03-pending-settings-equation-uses-only-its-seven-declared-contacts
  (subsetp-equal (svex-vars *s03-settings-pending-next-equation*) *s03-settings-contact-paths*)
  :hints (("Goal" :in-theory (union-theories '((:e subsetp-equal) (:e svex-vars)) (theory 'minimal-theory))))))

(local (defthmd s03-projected-settings-contacts-agree-with-the-full-parser-cut
  (svex-envs-agree (svex-vars *s03-settings-pending-next-equation*)
      (pairlis$ *s03-parser-input-and-state-paths* (s03-measured-paths *s03-parser-input-and-state-paths* pre))
      (pairlis$ *s03-settings-contact-paths* (s03-measured-paths *s03-settings-contact-paths* pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths svex-envs-agree-by-witness svex-env-lookup-of-cons-split
                            4vec-fix-of-4vec 4vec-p-of-svex-env-lookup)
                           (svex-env-lookup 4vec-fix))))))

(local (defthmd s03-the-pending-seed-field-is-the-seventh-parser-result
  (equal (nth 6 (s03-update-observed-parser-state inputs))
         (svex-eval *s03-settings-pending-next-equation* (pairlis$ *s03-parser-input-and-state-paths* inputs)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-update-observed-parser-state svexlist-eval-of-cons
                                        nth (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-pending-seed-is-the-parser-result-at-index-six
  (equal (nth 6 (s03-measured-paths *s03-parser-output-state-paths* post))
         (car (s03-measured-paths '("pending_seed") post)))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth)))))

(local (defthmd s03-parser-result-list-equality-projects-the-measured-seed
  (implies (equal (s03-measured-paths *s03-parser-output-state-paths* post) outputs)
    (equal (car (s03-measured-paths '("pending_seed") post)) (nth 6 outputs)))
  :hints (("Goal" :use s03-the-measured-pending-seed-is-the-parser-result-at-index-six
           :in-theory (theory 'minimal-theory)))))

(local (defthmd s03-a-defined-settings-cut-evaluates-the-capture-or-hold-clock
  (let ((inputs (list rst valid sending index opcode byte old)))
    (implies (s03-settings-cut-defined-p inputs)
      (equal (svex-eval *s03-settings-pending-next-equation* (pairlis$ *s03-settings-contact-paths* inputs))
             (s03-settings-capture-step inputs))))
  :hints (("Goal"
           :use ((:instance s03-pending-settings-equation-captures-or-holds-with-four-state-old-data
                            (upper (4vec->upper old)) (lower (4vec->lower old)))
                 (:instance 4vec-elim (x old)))
           :in-theory (union-theories '(s03-settings-cut-defined-p car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-evaluating-the-measured-settings-cut-uses-the-seven-defined-contacts
  (let ((inputs (s03-measured-paths *s03-settings-contact-paths* pre)))
    (implies (s03-settings-cut-defined-p inputs)
      (equal (svex-eval *s03-settings-pending-next-equation* (pairlis$ *s03-settings-contact-paths* inputs))
             (s03-settings-capture-step inputs))))
  :hints (("Goal"
           :use ((:instance s03-a-defined-settings-cut-evaluates-the-capture-or-hold-clock
                            (rst (svex-env-lookup "rst_n" pre)) (valid (svex-env-lookup "rx_valid" pre))
                            (sending (svex-env-lookup "sending" pre)) (index (svex-env-lookup "rx_index" pre))
                            (opcode (svex-env-lookup "opcode" pre)) (byte (svex-env-lookup "rx_byte" pre))
                            (old (svex-env-lookup "pending_seed" pre))))
           :in-theory (union-theories '(s03-measured-paths (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-settings-transition-captures-the-observed-byte-or-preserves-the-pending-seed
  (b* (((mv & pre post) (s03-source-edge env))
       (inputs (s03-measured-paths *s03-settings-contact-paths* pre)))
    (implies (s03-settings-cut-defined-p inputs)
      (equal (car (s03-measured-paths '("pending_seed") post)) (s03-settings-capture-step inputs))))
  :hints (("Goal"
           :use (stories260k-fit03-parser-registers-step-from-the-observed-source-inputs
                 (:instance s03-parser-result-list-equality-projects-the-measured-seed
                            (post (mv-nth 2 (s03-source-edge env)))
                            (outputs (s03-update-observed-parser-state
                                      (s03-measured-paths *s03-parser-input-and-state-paths* (mv-nth 1 (s03-source-edge env))))))
                 (:instance s03-projected-settings-contacts-agree-with-the-full-parser-cut
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance svex-eval-when-envs-agree
                            (x *s03-settings-pending-next-equation*)
                            (env1 (pairlis$ *s03-parser-input-and-state-paths*
                                            (s03-measured-paths *s03-parser-input-and-state-paths* (mv-nth 1 (s03-source-edge env)))))
                            (env2 (pairlis$ *s03-settings-contact-paths*
                                            (s03-measured-paths *s03-settings-contact-paths* (mv-nth 1 (s03-source-edge env))))))
                 (:instance s03-evaluating-the-measured-settings-cut-uses-the-seven-defined-contacts
                            (pre (mv-nth 1 (s03-source-edge env)))))
           :in-theory (union-theories '(s03-the-pending-seed-field-is-the-seventh-parser-result
                                        (:e svex-vars) cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
