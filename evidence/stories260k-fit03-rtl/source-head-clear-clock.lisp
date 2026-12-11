(in-package "SV")
(include-book "source-head-clear-pipeline"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-copy-control-equations-issue-only-at-age-two-and-select-the-simple-datapath
  (implies (unsigned-byte-p 3 age)
    (equal (svexlist-eval *s03-head-mac-gate-equations* (pairlis$ *s03-head-mac-gate-locals* (list age 1 0)))
           (list (if (equal age 2) 1 0) 0)))
  :rule-classes nil))

(local (defthmd s03-the-physical-copy-control-projection-uses-the-common-compiled-equations
  (s03-pre-probe-cut-p *s03-head-mac-gate-locals* *s03-head-mac-gate-inputs*
                       *s03-head-mac-gate-outputs* *s03-head-mac-gate-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-released-clear-exposes-its-measured-age-and-copy-decode
  (implies (and (s03-released-head-state-p pre 98 age row 0)
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) '(0 98 1 512 1 1 0))
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre) (list 1 0 retire retire row)))
    (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 0))
         (equal (s03-head-contact "op" pre) 0) (equal (s03-head-contact "pc" pre) 98)))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-released-head-state-p s03-head-contact)))))

(defthmd s03-a-released-logit-clear-issues-only-on-the-third-clock-and-selects-zero-copy
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre 98 age row 0)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (and (equal (s03-head-contact "op" pre) 0)
           (equal (s03-head-contact "arg0" pre) 0)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "multiply" pre) 0))))
  :hints (("Goal"
           :use ((:instance s03-released-head-contacts-use-the-two-fixed-decodes (pc 98) (column 0))
                 (:instance s03-released-head-contacts-fix-the-retirement-clock (pc 98) (column 0))
                 (:instance s03-the-released-clear-exposes-its-measured-age-and-copy-decode
                            (pre (mv-nth 1 (s03-work-edge env))) (retire (if (equal age 7) 1 0)))
                 s03-the-physical-copy-control-projection-uses-the-common-compiled-equations
                 s03-the-copy-control-equations-issue-only-at-age-two-and-select-the-simple-datapath
                 stories260k-fit03-the-physical-logit-clear-instruction-selects-immediate-zero
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-mac-gate-locals*) (inputs *s03-head-mac-gate-inputs*)
                            (outputs *s03-head-mac-gate-outputs*) (expressions *s03-head-mac-gate-equations*)))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-simple-copy-value-is-the-saved-register-around-a-configured-clock
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "simple_value" pre) (nth 8 (s03-physical-head-mac-registers prior)))
         (equal (s03-head-contact "simple_value" post) (nth 8 (s03-physical-head-mac-registers next)))))
  :hints (("Goal" :use (stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge)
           :in-theory (e/d (s03-head-contact s03-measured-paths nth)
                           (s03-work-edge s03-source-edge-environment s03-physical-head-mac-registers svex-env-lookup))))))

(local (defthmd s03-the-clear-control-contacts-have-their-compiled-bit-widths
  (implies (s03-four-state-words-fit-the-declared-widths-p *s03-head-contact-widths*
                                                         (s03-measured-paths *s03-head-width-paths* pre))
    (and (s03-bit-contact-components-fit-p "live" pre)
         (s03-bit-contact-components-fit-p "slow" pre)
         (s03-bit-contact-components-fit-p "final_age" pre)))
  :hints (("Goal"
           :in-theory (enable s03-four-state-words-fit-the-declared-widths-p s03-measured-paths
                              s03-bit-contact-components-fit-p s03-head-contact bitp)))))

(defthm stories260k-fit03-a-released-logit-clear-issues-and-carries-zero-and-retires-it-to-the-selected-row
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (old (nth 8 (s03-physical-head-mac-registers prior)))
       (new (nth 8 (s03-physical-head-mac-registers next))))
    (implies (and (s03-released-head-state-p pre 98 age row 0)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row) (unsigned-byte-p 9 probe) (unsigned-byte-p 6 lane))
      (and (implies (or (equal age 2) (equal old 0)) (equal new 0))
           (equal (s03-physical-final-normalization-word lane next) (s03-physical-final-normalization-word lane prior))
           (implies (or (not (equal age 7)) (not (equal row probe)) (equal old 0))
             (equal (s03-physical-logit-row probe next)
                    (if (and (equal age 7) (equal probe row)) 0 (s03-physical-logit-row probe prior)))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-logit-clear-issues-only-on-the-third-clock-and-selects-zero-copy
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-the-zero-clear-copy-issues-holds-and-drives-the-measured-result-word
                            (env (s03-source-edge-environment prior pins common)))
                 s03-the-simple-copy-value-is-the-saved-register-around-a-configured-clock
                 (:instance s03-the-clear-control-contacts-have-their-compiled-bit-widths
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-head-control-and-loop-probes-fit-their-four-state-widths
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance stories260k-fit03-a-configured-head-clock-frames-normalization-and-all-unwritten-logit-rows
                            (pc 98) (column 0) (norm-col lane)))
           :in-theory (union-theories '((:e 4vec-zero-ext) (:e unsigned-byte-p)) (theory 'minimal-theory))))
  :rule-classes nil)
