(in-package "SV")
(include-book "source-pre-head-scalar-banks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-normalization-scalar-fetch-locals* '("pc" "age" "live"))
(defconst *s03-normalization-scalar-fetch-inputs*
  (s260-child-paths '("core") *s03-normalization-scalar-fetch-locals*))
(defconst *s03-normalization-scalar-fetch-outputs*
  '(("core" . "ss_fetch") ("core" . "den_fetch") ("core" . "a_fetch")))

(defconst *s03-normalization-scalar-fetch-expressions*
  (s260-source-control-expressions '("ss_fetch" "den_fetch" "a_fetch")
    (list (cons "live" "live"))))

(local (defthmd s03-the-normalization-scalar-fetch-gates-are-the-actual-source-probes
  (s03-pre-probe-cut-p *s03-normalization-scalar-fetch-locals* *s03-normalization-scalar-fetch-inputs*
                      *s03-normalization-scalar-fetch-outputs* *s03-normalization-scalar-fetch-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-normalization-scalar-fetch-enables-select-the-three-reference-banks
  (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live))
    (let ((fetching (and (equal age 0) (equal live 1))))
      (equal (svexlist-eval *s03-normalization-scalar-fetch-expressions*
                            (pairlis$ *s03-normalization-scalar-fetch-locals* (list pc age live)))
             (list (if (and fetching (member-equal pc '(91 92))) 1 0)
                   (if (and fetching (member-equal pc '(93 96))) 1 0)
                   (if (and fetching (member-equal pc '(95 96 97))) 1 0)))))
  :rule-classes nil))

(defthm stories260k-fit03-the-final-normalization-clocks-fetch-only-the-reference-scalar-operands-at-slot-entry
  (let ((pre (mv-nth 1 (s03-work-edge env)))
        (fetching (and (equal age 0) (equal live 1))))
    (implies (and (unsigned-byte-p 8 pc) (<= 90 pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc age live)))
      (equal (s03-measured-paths *s03-normalization-scalar-fetch-outputs* pre)
             (list (if (and fetching (member-equal pc '(91 92))) 1 0)
                   (if (and fetching (member-equal pc '(93 96))) 1 0)
                   (if (and fetching (member-equal pc '(95 96 97))) 1 0)))))
  :hints (("Goal"
           :use (s03-the-normalization-scalar-fetch-gates-are-the-actual-source-probes
                 s03-the-normalization-scalar-fetch-enables-select-the-three-reference-banks
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-normalization-scalar-fetch-locals*)
                            (inputs *s03-normalization-scalar-fetch-inputs*)
                            (outputs *s03-normalization-scalar-fetch-outputs*)
                            (expressions *s03-normalization-scalar-fetch-expressions*)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
