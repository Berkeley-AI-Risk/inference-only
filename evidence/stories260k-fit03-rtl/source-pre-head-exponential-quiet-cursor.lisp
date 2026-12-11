(in-package "SV")
(include-book "source-pre-head-exponential-fault-checks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-nonissue-fault"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-reached-exponential-sites-decode-the-exponential-opcode
  (implies (unsigned-byte-p 7 pos)
    (and (equal (car (s14-progress-decode 48 pos)) 2)
         (equal (car (s14-progress-decode 76 pos)) 2)))
  :rule-classes nil))

(local (defthmd s03-a-reached-exponential-cursor-selects-the-exponential-opcode
  (implies (and (member-equal pc '(48 76))
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (and (< pc 98) (equal (car (s14-progress-decode pc pos)) 2)))
  :hints (("Goal"
           :use (s03-the-two-reached-exponential-sites-decode-the-exponential-opcode
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(member-equal car-cons cdr-cons nth len true-listp (:e equal) (:e <)
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-released-exponential-clock-has-quiet-fault-checks-if-its-issue-response-is-healthy
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies (equal age 2)
                    (and (equal (s03-head-contact "exp_valid" pre) 1)
                         (equal (s03-head-contact "exp_fault" pre) 0)
                         (equal (s03-head-contact "exp_range" pre) 0))))
      (and (equal (s03-head-contact "op" pre) 2)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 7) 1 0))
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))))
  :hints (("Goal"
           :use (s03-a-reached-exponential-cursor-selects-the-exponential-opcode
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-the-measured-exponential-issue-with-a-good-response-cannot-raise-a-core-fault
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance s03-the-measured-exponential-operation-cannot-raise-a-core-fault-without-an-issue
                            (env (s03-source-edge-environment prior pin common))))
           :in-theory (union-theories '(member-equal (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
