(in-package "SV")
(include-book "source-head-mac-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-head-mac-gate-keys* '("issue" "multiply"))

(defun s03-extract-head-mac-gates (state)
  (declare (xargs :mode :program :stobjs state))
  (with-local-stobj moddb
    (mv-let (err equations state moddb)
      (with-local-stobj aliases
        (mv-let (err drivers saved state moddb aliases)
          (s03-flatten-source-core *s03-source-loadconfig* state moddb aliases)
          (declare (ignore saved))
          (mv err (s03-lookup-equations *s03-head-mac-gate-keys* drivers) state moddb)))
      (if err
          (er soft 's03-extract-head-mac-gates "Could not extract the physical MAC controls: ~x0" err)
        (value (list 'defconst '*s03-head-mac-gate-equations* (kwote equations)))))))

(make-event (s03-extract-head-mac-gates state))

(defconst *s03-head-mac-gate-locals* (svexlist-vars *s03-head-mac-gate-equations*))
(defconst *s03-head-mac-gate-inputs* (s03-head-cursor-input-paths *s03-head-mac-gate-locals*))
(defconst *s03-head-mac-gate-outputs* (s260-child-paths '("core") *s03-head-mac-gate-keys*))

(assert-event (equal *s03-head-mac-gate-locals* '("age" "live" "op")))

(local (defthmd s03-the-extracted-mac-gates-match-the-actual-service-contacts
  (s03-pre-probe-cut-p *s03-head-mac-gate-locals* *s03-head-mac-gate-inputs*
                       *s03-head-mac-gate-outputs* *s03-head-mac-gate-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-core-mac-issues-at-age-two-and-selects-the-multiplier
  (implies (unsigned-byte-p 3 age)
    (equal (svexlist-eval *s03-head-mac-gate-equations* (pairlis$ *s03-head-mac-gate-locals* (list age 1 6)))
           (list (if (equal age 2) 1 0) 1)))
  :rule-classes nil))

(local (defthmd s03-the-released-tied-head-exposes-the-measured-age-and-mac-decode
  (implies (and (s03-released-head-state-p pre 99 age row column)
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) '(6 99 1 512 64 1 1))
                (equal (s03-measured-paths *s03-head-physical-control-outputs* pre)
                       (list 1 0 retire retire row)))
    (and (equal (s03-measured-paths *s03-head-mac-gate-inputs* pre) (list age 1 6))
         (equal (s03-head-contact "age" pre) age)
         (equal (s03-head-contact "op" pre) 6)
         (equal (s03-head-contact "live" pre) 1)
         (equal (s03-head-contact "use_w10" pre) 1)))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths s03-released-head-state-p s03-head-contact)))))

(defthm stories260k-fit03-a-released-tied-logit-slot-selects-the-trained-lane-and-issues-on-its-third-clock
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (s03-released-head-state-p pre 99 age row column)
                  (unsigned-byte-p 3 age) (unsigned-byte-p 9 row)
                  (s03-bit-contact-components-fit-p "live" pre)
                  (s03-bit-contact-components-fit-p "slow" pre)
                  (s03-bit-contact-components-fit-p "final_age" pre))
      (equal (s03-measured-paths
              '(("core" . "issue") ("core" . "multiply") ("core" . "use_w10")
                ("core" . "op") ("core" . "live") ("core" . "age")) pre)
             (list (if (equal age 2) 1 0) 1 1 6 1 age))))
  :hints (("Goal"
           :use ((:instance s03-released-head-contacts-use-the-two-fixed-decodes (pc 99))
                 (:instance s03-released-head-contacts-fix-the-retirement-clock (pc 99))
                 (:instance s03-the-released-tied-head-exposes-the-measured-age-and-mac-decode
                            (pre (mv-nth 1 (s03-work-edge env))) (retire (if (equal age 7) 1 0)))
                 s03-the-extracted-mac-gates-match-the-actual-service-contacts
                 s03-the-core-mac-issues-at-age-two-and-selects-the-multiplier
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-head-mac-gate-locals*) (inputs *s03-head-mac-gate-inputs*)
                            (outputs *s03-head-mac-gate-outputs*) (expressions *s03-head-mac-gate-equations*)))
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e svar) car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
