(in-package "SV")
(include-book "source-normalization-gain-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-final-gain-read-enable-paths* '(("core" . "weight_read")))
(defconst *s03-final-gain-read-enable-expressions*
  (s260-source-control-expressions '("weight_read") (list (cons "live" "live"))))

(local (defthmd s03-the-source-gain-enable-is-the-physical-weight-read-contact
  (s03-pre-probe-cut-p *s03-normalization-scalar-fetch-locals* *s03-normalization-scalar-fetch-inputs*
                      *s03-final-gain-read-enable-paths* *s03-final-gain-read-enable-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-final-gain-weight-port-reads-only-on-the-entry-clock
  (implies (unsigned-byte-p 7 age)
    (equal (svexlist-eval *s03-final-gain-read-enable-expressions*
                          (pairlis$ *s03-normalization-scalar-fetch-locals* (list 94 age 1)))
           (list (if (equal age 0) 1 0))))
  :rule-classes nil))

(defthmd s03-the-measured-final-gain-clock-enables-its-trained-rom-read-only-on-entry
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 7 age)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list 94 age 1)))
      (equal (car (s03-measured-paths *s03-weight-read-physical-paths* pre)) (if (equal age 0) 1 0))))
  :hints (("Goal"
           :use (s03-the-source-gain-enable-is-the-physical-weight-read-contact
                 s03-the-final-gain-weight-port-reads-only-on-the-entry-clock
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-normalization-scalar-fetch-locals*)
                            (inputs *s03-normalization-scalar-fetch-inputs*)
                            (outputs *s03-final-gain-read-enable-paths*)
                            (expressions *s03-final-gain-read-enable-expressions*)))
           :in-theory (union-theories '(s03-measured-paths (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-a-defined-ten-bit-gain-is-unchanged-by-the-physical-hold-crop
  (implies (unsigned-byte-p 10 gain) (equal (4vec-zero-ext 10 gain) gain))
  :hints (("Goal" :in-theory (enable 4vec-zero-ext 4vec-concat 4vec->upper 4vec->lower 4vec
                                     2vec-p 2vec->val acl2::loghead-identity)))))

(defthm stories260k-fit03-the-age-one-final-gain-clock-holds-the-preceding-physical-trained-coefficient
  (b* (((mv & pre post) (s03-work-edge env))
       (word (s03-head-contact "weight_q" pre)))
    (implies (and (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) '(94 1 1))
                  (unsigned-byte-p 10 word))
      (equal (s03-head-contact "weight_q" post) word)))
  :hints (("Goal"
           :use ((:instance s03-the-measured-final-gain-clock-enables-its-trained-rom-read-only-on-entry (age 1))
                 s03-fit03-physical-weight-pre-read-selects-the-source-image
                 (:instance s03-a-defined-ten-bit-gain-is-unchanged-by-the-physical-hold-crop
                            (gain (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s260-weight-read-or-hold
                            (en 0) (m (svex-env-lookup *s03-weight-rom-port* env))
                            (a (svex-env-lookup (make-svar :name '("core" . "weight_addr")) (mv-nth 1 (s03-work-edge env))))
                            (old (s03-head-contact "weight_q" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-weight-clock-values s03-measured-paths s03-head-contact
                                        4vec-p-of-svex-env-lookup (:e svar) (:e bitp) (:e pairlis$)
                                        (:e unsigned-byte-p) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
