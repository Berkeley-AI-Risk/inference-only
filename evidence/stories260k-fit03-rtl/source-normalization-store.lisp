(in-package "SV")
(include-book "source-head-scratch-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defun s03-load-normalization-write-address (state moddb aliases)
  (declare (xargs :mode :program :stobjs (state moddb aliases)))
  (b* (((mv err drivers & state moddb aliases)
        (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases))
       ((when err) (mv err nil state moddb aliases))
       (term (svex-lookup "n_wa" drivers)))
    (if (and term (subsetp-equal (svex-vars term) *s03-head-memory-control-inputs*))
        (mv nil term state moddb aliases)
      (mv :unexpected-n-write-address nil state moddb aliases))))

(defun s03-normalization-write-address-event (state)
  (declare (xargs :mode :program :stobjs state))
  (b* (((mv err term state)
        (with-local-stobj moddb
          (mv-let (err term state moddb)
            (with-local-stobj aliases
              (mv-let (err term state moddb aliases)
                (s03-load-normalization-write-address state moddb aliases)
                (mv err term state moddb)))
            (mv err term state)))))
    (if err (er soft 's03-normalization-write-address-event "Could not extract the source normalization write address: ~x0" err)
      (value (list 'defconst '*s03-normalization-write-address* (kwote term))))))

(make-event (s03-normalization-write-address-event state))

(defconst *s03-normalization-store-paths*
  (append (nthcdr 4 *s03-head-memory-control-paths*) '(("core" . "n_wa"))))
(defconst *s03-normalization-store-equations*
  (append (nthcdr 4 *s03-head-memory-control-equations*) (list *s03-normalization-write-address*)))

(local (defthmd s03-the-physical-normalization-write-controls-match-the-extracted-decoder
  (s03-pre-probe-cut-p *s03-head-memory-control-inputs* *s03-head-memory-control-input-paths*
                       *s03-normalization-store-paths* *s03-normalization-store-equations*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-source-normalization-store-site-selects-the-result-lane-and-disables-reads
  (implies (unsigned-byte-p 6 lane)
    (equal (svexlist-eval *s03-normalization-store-equations*
                         (pairlis$ *s03-head-memory-control-inputs* (list 97 7 lane 0 1 1)))
           (list 0 0 1 lane)))
  :rule-classes nil))

(local (defthmd s03-the-decoded-normalization-store-values-are-the-actual-six-ram-port-words
  (implies (equal (s03-measured-paths *s03-normalization-store-paths* pre) (list 0 0 1 lane))
    (equal (s260-port-values (s260-array-port-paths "n") pre)
           (list (s03-head-contact "n_q" pre) 0 0 1 lane (s03-head-contact "result" pre))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact s260-port-values
                              s260-array-port-paths (:e s260-array-fields) (:e s260-child-paths))))))

(defthm stories260k-fit03-the-measured-final-normalization-store-writes-just-the-retiring-lane
  (b* (((mv next pre &) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list 97 7 lane 0 1 1)))
      (equal (s03-physical-final-normalization-word probe next)
             (if (equal probe lane) (4vec-zero-ext 16 (s03-head-contact "result" pre))
               (s03-physical-final-normalization-word probe env)))))
  :hints (("Goal"
           :use (s03-the-physical-normalization-write-controls-match-the-extracted-decoder
                 s03-the-source-normalization-store-site-selects-the-result-lane-and-disables-reads
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-memory-control-inputs*) (inputs *s03-head-memory-control-input-paths*)
                            (outputs *s03-normalization-store-paths*) (expressions *s03-normalization-store-equations*))
                 (:instance s03-the-decoded-normalization-store-values-are-the-actual-six-ram-port-words
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("n" 16 64 6))))
           :in-theory (union-theories '(s03-physical-final-normalization-word unsigned-byte-p integer-range-p
                                        natp (:e member-equal) (:e bitp) (:e expt) (:e equal) (:e not) (:e zp)
                                        mv-nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
