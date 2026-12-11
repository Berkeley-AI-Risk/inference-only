(in-package "SV")
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-physical-pre-normalization-x-word (lane saved)
  (s260-memory-word 16 64 lane (svex-env-lookup (s260-array-memory-key "x") saved)))

(defconst *s03-final-normalization-x-paths*
  '(("core" . "x_re") ("core" . "x_ra") ("core" . "x_we")))

(defconst *s03-final-normalization-x-expressions*
  (let ((cut (list (cons "live" "live") (cons "store" "store"))))
    (list (s14-node "x_re" 1 cut) (s14-node "x_ra" 6 cut) (s14-node "x_we" 1 cut))))

(local (defthmd s03-the-x-read-and-write-controls-come-from-the-actual-source-ports
  (s03-pre-probe-cut-p *s03-head-memory-control-inputs* *s03-head-memory-control-input-paths*
                      *s03-final-normalization-x-paths* *s03-final-normalization-x-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-final-normalization-reads-x-only-at-the-square-and-gain-fetch-clocks
  (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 age)
                (unsigned-byte-p 6 lane) (unsigned-byte-p 10 column) (bitp store))
    (let ((reading-instruction (member-equal pc '(91 94))))
      (equal (svexlist-eval *s03-final-normalization-x-expressions*
                            (pairlis$ *s03-head-memory-control-inputs* (list pc age lane column 1 store)))
             (list (if (and reading-instruction (equal age 0)) 1 0) (if reading-instruction lane 0) 0))))
  :rule-classes nil))

(local (defthmd s03-the-x-control-observations-project-the-scratch-bank-ports
  (let ((flags (s03-measured-paths *s03-final-normalization-x-paths* pre))
        (ports (s260-port-values (s260-array-port-paths "x") pre)))
    (and (equal (nth 1 ports) (nth 0 flags))
         (equal (nth 2 ports) (nth 1 flags))
         (equal (nth 3 ports) (nth 2 flags))
         (equal (nth 0 ports) (s03-head-contact "x_q" pre))
         (equal (svex-env-lookup (s260-array-q-key "x") post) (s03-head-contact "x_q" post))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s260-port-values s260-array-port-paths
                              s03-head-contact (:e s260-array-q-key) (:e s260-array-fields)
                              (:e s260-child-paths) nth)))))

(defconst *s03-final-normalization-activation-var*
  (list (svex-var (s260-array-memory-key "x"))))

(local (defthmd s03-the-activation-array-key-is-a-saved-service-delay
  (let ((vars (svexlist-vars *s03-final-normalization-activation-var*)))
    (and (equal (svarlist-fix vars) vars)
         (subsetp-equal vars (svarlist-fix (svex-alist-keys (car *s03-machine*))))
         (not (intersectp-equal vars (list* "rst_n" "uart_rx" *s03-fixed-config-keys*)))))
  :hints (("Goal"
           :in-theory (union-theories '((:e svex-var) (:e s260-array-memory-key) (:e svexlist-vars)
                                        (:e svarlist-fix) (:e subsetp-equal) (:e svex-alist-keys) (:e intersectp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-activation-expression-reads-the-array-from-the-environment
  (equal (svexlist-eval *s03-final-normalization-activation-var* env)
         (list (svex-env-lookup (s260-array-memory-key "x") env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-kind svex-var->name
                                  (:e s260-array-memory-key))
                                 (svex-env-lookup))))))

(local (defthmd s03-reading-the-activation-array-from-a-work-environment-reads-the-saved-state
  (equal (s03-physical-pre-normalization-x-word lane (s03-source-edge-environment prior pins common))
         (s03-physical-pre-normalization-x-word lane prior))
  :hints (("Goal"
           :use (s03-the-activation-array-key-is-a-saved-service-delay
                 (:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-final-normalization-activation-var*)))
           :in-theory (union-theories '(s03-physical-pre-normalization-x-word
                                        s03-the-activation-expression-reads-the-array-from-the-environment cons-equal)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-an-activation-bank-clock-has-all-three-return-fields
  (and (consp (s03-work-edge env))
       (consp (cdr (s03-work-edge env)))
       (consp (cddr (s03-work-edge env))))
  :hints (("Goal" :in-theory (enable s03-work-edge)))))

(defthm stories260k-fit03-final-normalization-preserves-the-activation-bank-and-fetches-the-selected-lane
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (read (and (member-equal pc '(91 94)) (equal age 0))))
    (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 age)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (unsigned-byte-p 10 column) (bitp store)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre) (list pc age lane column 1 store)))
      (and (equal (s03-physical-pre-normalization-x-word probe next)
                  (s03-physical-pre-normalization-x-word probe prior))
           (equal (s03-head-contact "x_q" post)
                  (if read (s03-physical-pre-normalization-x-word lane prior)
                    (4vec-zero-ext 16 (s03-head-contact "x_q" pre)))))))
  :hints (("Goal"
           :use (s03-the-x-read-and-write-controls-come-from-the-actual-source-ports
                 s03-the-final-normalization-reads-x-only-at-the-square-and-gain-fetch-clocks
                 (:instance s03-an-activation-bank-clock-has-all-three-return-fields
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-x-control-observations-project-the-scratch-bank-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-head-memory-control-inputs*) (inputs *s03-head-memory-control-input-paths*)
                            (outputs *s03-final-normalization-x-paths*) (expressions *s03-final-normalization-x-expressions*))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("x" 16 64 6)) (env (s03-source-edge-environment prior pins common)))
                 s03-reading-the-activation-array-from-a-work-environment-reads-the-saved-state
                 (:instance s03-reading-the-activation-array-from-a-work-environment-reads-the-saved-state (lane probe)))
           :in-theory (union-theories '(s03-physical-pre-normalization-x-word unsigned-byte-p integer-range-p natp
                                        member-equal (:e member-equal) (:e bitp) (:e expt) (:e equal) (:e <) (:e zp)
                                        (:e binary-+) mv-nth nth cons-equal car-cons cdr-cons default-car default-cdr)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
