(in-package "SV")
(include-book "source-normalization-store"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-scratch-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-layer-output-bank-gates-are-actual-observed-source-contacts
  (s03-pre-probe-cut-p *s03-head-memory-control-inputs* *s03-head-memory-control-input-paths*
                       *s03-normalization-store-paths* *s03-normalization-store-equations*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-in-layer-rms-the-normalized-bank-writes-only-at-the-saturation-sites
  (implies (and (member-equal pc '(6 7 8 9 63 64 65 66)) (unsigned-byte-p 7 age)
                (unsigned-byte-p 6 lane) (bitp retire))
    (equal (svexlist-eval *s03-normalization-store-equations*
                         (pairlis$ *s03-head-memory-control-inputs* (list pc age lane 0 1 retire)))
           (list 0 0 (if (member-equal pc '(9 66)) retire 0)
                     (if (member-equal pc '(9 66)) lane 0))))
  :rule-classes nil))

(local (defthmd s03-the-layer-normalized-bank-control-and-result-observations-give-its-physical-ports
  (and (equal (nth 0 (s03-measured-paths *s03-normalization-store-paths* pre))
              (nth 1 (s260-port-values (s260-array-port-paths "n") pre)))
       (equal (nth 2 (s03-measured-paths *s03-normalization-store-paths* pre))
              (nth 3 (s260-port-values (s260-array-port-paths "n") pre)))
       (equal (nth 3 (s03-measured-paths *s03-normalization-store-paths* pre))
              (nth 4 (s260-port-values (s260-array-port-paths "n") pre)))
       (equal (nth 5 (s260-port-values (s260-array-port-paths "n") pre))
              (s03-head-contact "result" pre)))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-head-contact s260-port-values nth
                              s260-array-port-paths (:e s260-array-fields) (:e s260-child-paths))))))

(local (defthmd s03-a-layer-output-bank-clock-returns-its-state-and-both-observations
  (and (consp (s03-work-edge env)) (consp (cdr (s03-work-edge env))) (consp (cddr (s03-work-edge env))))
  :hints (("Goal" :in-theory (enable s03-work-edge)))))

(defthm stories260k-fit03-a-layer-rms-clock-writes-only-the-selected-normalized-word-on-saturation-retirement
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (member-equal pc '(6 7 8 9 63 64 65 66)) (unsigned-byte-p 7 age)
                  (unsigned-byte-p 6 lane) (unsigned-byte-p 6 probe) (bitp retire)
                  (equal (s03-measured-paths *s03-head-memory-control-input-paths* pre)
                         (list pc age lane 0 1 retire)))
      (equal (s03-physical-final-normalization-word probe next)
             (if (and (equal retire 1) (member-equal pc '(9 66)) (equal probe lane))
                 (4vec-zero-ext 16 (s03-head-contact "result" pre))
               (s03-physical-final-normalization-word probe prior)))))
  :hints (("Goal"
           :use (s03-the-layer-output-bank-gates-are-actual-observed-source-contacts
                 (:instance s03-a-layer-output-bank-clock-returns-its-state-and-both-observations
                            (env (s03-source-edge-environment prior pins common)))
                 s03-in-layer-rms-the-normalized-bank-writes-only-at-the-saturation-sites
                 (:instance s03-the-layer-normalized-bank-control-and-result-observations-give-its-physical-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (env (s03-source-edge-environment prior pins common))
                            (locals *s03-head-memory-control-inputs*) (inputs *s03-head-memory-control-input-paths*)
                            (outputs *s03-normalization-store-paths*) (expressions *s03-normalization-store-equations*))
                 (:instance stories260k-fit03-an-observed-scratch-clock-reads-the-old-word-and-preserves-unwritten-rows
                            (row '("n" 16 64 6)) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-head-logit-and-normalization-words-use-the-saved-arrays-in-each-configured-edge
                            (col probe) (row 0)))
           :in-theory (union-theories '(s03-physical-final-normalization-word unsigned-byte-p integer-range-p natp
                                        (:e member-equal) member-equal bitp (:e bitp) (:e expt) (:e equal)
                                        (:e not) (:e zp) (:e binary-+) mv-nth nth cons-equal car-cons cdr-cons default-car default-cdr)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
