(in-package "SV")
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defthmd s03-known-unsigned-sampler-words-decode-without-changing-their-value
  (implies (and (posp width) (unsigned-byte-p width raw))
    (equal (s260-pin-word raw width nil) raw))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                              acl2::loghead-identity))))

(defthmd s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
  (implies (and (equal (s03-measured-paths *s03-sampler-register-observation-paths* observation) saved)
                (natp index) (< index (len *s03-sampler-register-observation-paths*))
                (equal (nth index *s03-sampler-register-observation-paths*) (cons "sampler" name))
                (posp width) (unsigned-byte-p width (nth index saved)))
    (equal (s03-sampler-effect-word name width nil observation) (nth index saved)))
  :hints (("Goal"
           :use ((:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word (signedp nil))
                 (:instance s03-known-unsigned-sampler-words-decode-without-changing-their-value (raw (nth index saved))))
           :in-theory (theory 'minimal-theory))))

(defthmd s03-saved-rng-observation-is-the-pair-of-known-saved-state-words
  (implies (and (equal (s03-measured-paths *s03-sampler-register-observation-paths* observation) saved)
                (unsigned-byte-p 64 (nth 13 saved))
                (unsigned-byte-p 64 (nth 14 saved)))
    (equal (s03-sampler-effect-rng observation) (list (nth 13 saved) (nth 14 saved))))
  :hints (("Goal"
           :use ((:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (name "state_lo") (index 13) (width 64))
                 (:instance s03-observed-unsigned-sampler-fields-equal-their-defined-saved-register-values
                            (name "state_hi") (index 14) (width 64)))
           :in-theory (union-theories '(s03-sampler-effect-rng (:e len) (:e nth) (:e cons) (:e posp)
                                        (:e natp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
