(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-observed-accesses" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defconst *s03-normal-argument-byte-paths* '("low_byte" "high_byte")))
(local (defconst *s03-normal-argument-output-paths* '("argument")))
(local (defconst *s03-normal-argument-byte-expression*
  (list (svex-call 'concat (list 8 "low_byte" (svex-call 'concat (list 4 "high_byte" 0)))))))

(local (defthmd s03-the-normal-argument-is-the-source-packed-header-byte-cut
  (s03-pre-probe-cut-p *s03-normal-argument-byte-paths* *s03-normal-argument-byte-paths*
                      *s03-normal-argument-output-paths* *s03-normal-argument-byte-expression*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-compiled-normal-argument-encodes-the-two-typed-bytes
  (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 4 hi))
    (equal (svexlist-eval *s03-normal-argument-byte-expression*
                         (pairlis$ *s03-normal-argument-byte-paths* (list lo hi)))
           (list (+ lo (* 256 hi)))))
  :rule-classes nil))

(defthmd s03-the-measured-normal-packet-argument-is-the-typed-low-and-high-header-bytes
  (b* (((mv & pre &) (s03-work-edge env))
       (lo (s260-pin "low_byte" pre))
       (hi (s260-pin "high_byte" pre)))
    (implies (and (unsigned-byte-p 8 lo) (unsigned-byte-p 4 hi))
      (equal (s260-pin "argument" pre) (+ lo (* 256 hi)))))
  :hints (("Goal"
           :use (s03-the-normal-argument-is-the-source-packed-header-byte-cut
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-normal-argument-byte-paths*) (inputs *s03-normal-argument-byte-paths*)
                            (outputs *s03-normal-argument-output-paths*) (expressions *s03-normal-argument-byte-expression*))
                 (:instance s03-the-compiled-normal-argument-encodes-the-two-typed-bytes
                            (lo (s260-pin "low_byte" (mv-nth 1 (s03-work-edge env))))
                            (hi (s260-pin "high_byte" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-measured-paths s260-pin cons-equal car-cons cdr-cons
                                        (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
