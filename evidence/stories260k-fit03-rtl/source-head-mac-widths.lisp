(in-package "SV")
(include-book "source-head-mac-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-contact-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-mac-intermediate-widths* '(("accumulator" 64) ("product" 64)))
(defconst *s03-mac-intermediate-names* (strip-cars *s03-mac-intermediate-widths*))
(defconst *s03-mac-intermediate-paths* (s260-child-paths '("core") *s03-mac-intermediate-names*))
(defconst *s03-mac-intermediate-crops*
  (s03-sampler-storage-expressions *s03-mac-intermediate-widths* *s03-mac-intermediate-names*))

(local (defthmd s03-the-compiled-mac-intermediate-words-fit-the-two-declared-crops
  (s03-pre-probe-cut-p *s03-mac-intermediate-names* *s03-mac-intermediate-paths*
                       *s03-mac-intermediate-paths* *s03-mac-intermediate-crops*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-cropping-a-four-state-mac-word-to-64-bits-fits-each-component
  (let ((word (4vec-concat 64 value 0)))
    (and (unsigned-byte-p 64 (4vec->upper word)) (unsigned-byte-p 64 (4vec->lower word))))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(local (defthmd s03-the-two-mac-intermediate-crops-evaluate-to-width-64-words
  (equal (svexlist-eval *s03-mac-intermediate-crops* (pairlis$ *s03-mac-intermediate-names* (list a p)))
         (list (4vec-concat 64 a 0) (4vec-concat 64 p 0)))
  :hints (("Goal" :in-theory (e/d (svex-eval svex-kind svexlist-eval svex-apply svex-env-lookup)
                                  (4vec-concat 4vec-fix))))))

(local (defthmd s03-the-physical-mac-intermediate-probes-are-the-saved-register-positions
  (implies (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) saved)
    (equal (s03-measured-paths *s03-mac-intermediate-paths* pre)
           (list (nth 5 saved) (nth 6 saved))))
  :hints (("Goal" :in-theory (enable s03-measured-paths nth)))))

(defthm stories260k-fit03-the-compiled-mac-accumulator-and-product-always-fit-their-four-state-register-widths
  (b* ((prior-words (s03-physical-head-mac-registers prior))
       (a (nth 5 prior-words)) (p (nth 6 prior-words)))
    (and (unsigned-byte-p 64 (4vec->upper a)) (unsigned-byte-p 64 (4vec->lower a))
         (unsigned-byte-p 64 (4vec->upper p)) (unsigned-byte-p 64 (4vec->lower p))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
                            (pins nil) (common nil))
                 (:instance s03-the-physical-mac-intermediate-probes-are-the-saved-register-positions
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior nil nil))))
                            (saved (s03-physical-head-mac-registers prior)))
                 s03-the-compiled-mac-intermediate-words-fit-the-two-declared-crops
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-mac-intermediate-names*) (inputs *s03-mac-intermediate-paths*)
                            (outputs *s03-mac-intermediate-paths*) (expressions *s03-mac-intermediate-crops*)
                            (env (s03-source-edge-environment prior nil nil)))
                 (:instance s03-the-two-mac-intermediate-crops-evaluate-to-width-64-words
                            (a (nth 5 (s03-physical-head-mac-registers prior)))
                            (p (nth 6 (s03-physical-head-mac-registers prior)))))
           :in-theory (union-theories '(s03-cropping-a-four-state-mac-word-to-64-bits-fits-each-component
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
