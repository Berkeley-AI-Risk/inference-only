(in-package "SV")
(include-book "source-head-mac-arithmetic"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-contact-carry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defconst *s03-head-mac-saved-paths*
  (s260-child-paths '("core")
     '("logit_q" "weight_q" "n_q" "activation" "coefficient" "accumulator" "product" "mac_value" "simple_value")))

(defund s03-physical-head-mac-registers (saved)
  (svexlist-eval (s03-work-low-equations *s03-head-mac-saved-paths*) saved))

(local (defthmd s03-the-head-mac-registers-measure-their-physical-saved-words
  (s03-contact-saved-state-check-p *s03-head-mac-saved-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-contact-saved-state-check-p))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-head-mac-inputs-and-intermediates-are-the-physical-saved-registers-around-each-edge
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-measured-paths *s03-head-mac-saved-paths* pre) (s03-physical-head-mac-registers prior))
         (equal (s03-measured-paths *s03-head-mac-saved-paths* post) (s03-physical-head-mac-registers next))))
  :hints (("Goal"
           :use (s03-the-head-mac-registers-measure-their-physical-saved-words
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-head-mac-saved-paths*)))
           :in-theory (union-theories '(s03-physical-head-mac-registers) (theory 'minimal-theory))))
  :rule-classes nil)
