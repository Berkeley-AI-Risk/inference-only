(in-package "SV")
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-exponential-reference-cursors-increment-until-store
  (implies (and (unsigned-byte-p 3 age) (< age 7)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (and (equal (car (s14-progress-decode 48 pos)) 2)
         (equal (car (s14-progress-decode 76 pos)) 2)
         (equal (cadr (s14-progress-row (list 1 0 48 age i j k ell pos limit) 91))
                (list 1 0 48 (1+ age) i j k ell pos limit))
         (equal (cadr (s14-progress-row (list 1 0 76 age i j k ell pos limit) 91))
                (list 1 0 76 (1+ age) i j k ell pos limit))))
  :rule-classes nil))

(local (defthmd s03-incrementing-a-pre-retirement-age-keeps-the-progress-domain
  (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit)) (< age 7))
    (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                    (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))
           :in-theory (e/d (unsigned-byte-p integer-range-p nth) (s14-progress-decode))
           :do-not-induct t))))

(defthmd s03-a-released-healthy-exponential-clock-keeps-the-instruction-until-store
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (member-equal pc '(48 76)) (< age 7)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (implies (equal age 2) (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
      (and (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) 0)
           (equal (s03-pre-head-saved-cursor next) after)
           (s14-progress-domain after))))
  :hints (("Goal"
           :use (s03-the-two-exponential-reference-cursors-increment-until-store
                 s03-incrementing-a-pre-retirement-age-keeps-the-progress-domain
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-no-issue-and-no-store-disable-the-measured-fault-checks
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (pins pin)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p nth len true-listp
                                        member-equal car-cons cdr-cons (:e expt) (:e equal) (:e <)
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
