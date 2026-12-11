(in-package "SV")
(include-book "source-head-mac-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-clock-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-shared-issue-and-multiply-expression-is-the-actual-measured-cut
  (s03-pre-probe-cut-p *s03-head-mac-gate-locals* *s03-head-mac-gate-inputs*
                       *s03-head-mac-gate-outputs* *s03-head-mac-gate-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-a-live-issue-occurs-at-age-two-and-selects-multiplication-by-opcode
  (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
    (equal (svexlist-eval *s03-head-mac-gate-equations*
                         (pairlis$ *s03-head-mac-gate-locals* (list age 1 op)))
           (list (if (equal age 2) 1 0) (if (member-equal op '(5 6 7)) 1 0))))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-live-core-issues-at-age-two-and-selects-the-three-product-opcodes
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 op))
                  (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
      (equal (s03-measured-paths *s03-head-mac-gate-outputs* pre)
             (list (if (equal age 2) 1 0) (if (member-equal op '(5 6 7)) 1 0)))))
  :hints (("Goal"
           :use (s03-the-shared-issue-and-multiply-expression-is-the-actual-measured-cut
                 s03-a-live-issue-occurs-at-age-two-and-selects-multiplication-by-opcode
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-mac-gate-locals*) (inputs *s03-head-mac-gate-inputs*)
                            (outputs *s03-head-mac-gate-outputs*) (expressions *s03-head-mac-gate-equations*)))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)

(defconst *s03-pre-head-store-locals* '("final_age" "live"))
(defconst *s03-pre-head-store-inputs*
  (s260-child-paths '("core") *s03-pre-head-store-locals*))
(defconst *s03-pre-head-store-expression* (list (nth 3 (caddr *s03-head-schedule-equations*))))

(local (defthmd s03-the-source-store-expression-uses-the-measured-age-and-live-contacts
  (s03-pre-probe-cut-p *s03-pre-head-store-locals* *s03-pre-head-store-inputs*
                       '(("core" . "store")) *s03-pre-head-store-expression*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-live-store-is-the-retirement-bit
  (implies (bitp retire)
    (equal (svexlist-eval *s03-pre-head-store-expression*
                         (pairlis$ *s03-pre-head-store-locals* (list retire 1)))
           (list retire)))
  :rule-classes nil))

(defthm stories260k-fit03-the-measured-live-store-bit-is-the-decoded-instruction-retirement-bit
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
                  (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age op))
                  (unsigned-byte-p 7 age) (unsigned-byte-p 4 op))
      (equal (s03-measured-paths '(("core" . "store")) pre)
             (list (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0)))))
  :hints (("Goal"
           :use (s03-the-source-store-expression-uses-the-measured-age-and-live-contacts
                 stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                 (:instance s03-live-store-is-the-retirement-bit
                            (retire (if (equal age (if (member-equal op '(9 11)) 127 7)) 1 0)))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-pre-head-store-locals*) (inputs *s03-pre-head-store-inputs*)
                            (outputs '(("core" . "store"))) (expressions *s03-pre-head-store-expression*)))
           :in-theory (e/d (s03-measured-paths (:e svar) (:e pairlis$) bitp)
                           (s03-work-edge svexlist-eval))))
  :rule-classes nil)
