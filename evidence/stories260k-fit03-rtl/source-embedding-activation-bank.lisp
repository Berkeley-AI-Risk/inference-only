(in-package "SV")
(include-book "source-final-normalization-x-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defconst *s03-embedding-x-write-paths*
  '(("core" . "x_re") ("core" . "x_we") ("core" . "x_wa"))))

(local (defconst *s03-embedding-x-write-expressions*
  (let ((cut (list (cons "live" "live") (cons "store" "store"))))
    (list (s14-node "x_re" 1 cut) (s14-node "x_we" 1 cut) (s14-node "x_wa" 6 cut)))))

(local (defthmd s03-the-embedding-activation-bank-gates-are-physical-source-contacts
  (s03-pre-probe-cut-p *s03-head-memory-control-inputs* *s03-head-memory-control-input-paths*
                       *s03-embedding-x-write-paths* *s03-embedding-x-write-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-pc-one-writes-only-its-selected-activation-column-on-store
  (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 7 age) (bitp store))
    (equal (svexlist-eval *s03-embedding-x-write-expressions*
                         (pairlis$ *s03-head-memory-control-inputs* (list 1 age lane 0 1 store)))
           (list 0 store lane)))
  :rule-classes nil))

(local (defthmd s03-the-observed-activation-word-write-ports-select-the-physical-result
  (and (equal (s03-measured-paths *s03-embedding-x-write-paths* pre)
              (list (s03-head-contact "x_re" pre) (s03-head-contact "x_we" pre) (s03-head-contact "x_wa" pre)))
       (equal (s260-port-values (s260-array-port-paths "x") pre)
              (list (s03-head-contact "x_q" pre) (s03-head-contact "x_re" pre) (s03-head-contact "x_ra" pre)
                    (s03-head-contact "x_we" pre) (s03-head-contact "x_wa" pre) (s03-head-contact "result" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s260-port-values s260-array-port-paths
                                     s03-head-contact (:e s260-array-fields) (:e s260-child-paths) nth)))))

(local (defthmd s03-the-embedding-activation-word-is-read-from-the-saved-array
  (equal (s03-physical-pre-normalization-x-word lane (s03-source-edge-environment prior pins common))
         (s03-physical-pre-normalization-x-word lane prior))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-final-normalization-activation-var*)))
           :in-theory (union-theories '(s03-physical-pre-normalization-x-word svex-eval svex-kind svex-var->name
                                        svex-env-lookup svex-env-fastlookup (:e svar-fix)
                                        (:e svex-var) (:e s260-array-memory-key) (:e svexlist-vars)
                                        (:e svarlist-fix) (:e subsetp-equal) (:e svex-alist-keys) (:e intersectp-equal)
                                        svexlist-eval-of-cons svexlist-eval-nil car-cons cons-equal)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-a-physical-embedding-clock-updates-only-the-retiring-activation-lane-with-the-measured-result
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (bitp store)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list 1 age lane 0 1 store)))
      (equal (s03-physical-pre-normalization-x-word probe next)
             (if (and (equal store 1) (equal probe lane)) (4vec-zero-ext 16 (s03-head-contact "result" pre))
               (s03-physical-pre-normalization-x-word probe prior)))))
  :hints (("Goal"
           :use (s03-the-embedding-activation-bank-gates-are-physical-source-contacts
                 s03-pc-one-writes-only-its-selected-activation-column-on-store
                 (:instance s03-the-observed-activation-word-write-ports-select-the-physical-result
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-head-memory-control-inputs*) (inputs *s03-head-memory-control-input-paths*)
                            (outputs *s03-embedding-x-write-paths*) (expressions *s03-embedding-x-write-expressions*))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("x" 16 64 6)) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-embedding-activation-word-is-read-from-the-saved-array (lane probe)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-physical-pre-normalization-x-word unsigned-byte-p integer-range-p natp
                                          (:e member-equal) (:e bitp) (:e expt) (:e equal) (:e <) (:e zp)
                                          (:e binary-+) nth cons-equal car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
