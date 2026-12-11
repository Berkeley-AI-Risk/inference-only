(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-reference-iterative-cursor-steps-on-every-nonretiring-age
  (implies (and (unsigned-byte-p 8 pc) (< pc 98)
                (unsigned-byte-p 7 age) (< age 127)
                (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                (member-equal (car (s14-progress-decode pc pos)) '(9 11)))
    (equal (cadr (s14-progress-row (list 1 0 pc age i j k ell pos limit) 91))
           (list 1 0 pc (1+ age) i j k ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-incrementing-a-nonretiring-iterative-age-keeps-the-progress-domain
  (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                (member-equal (car (s14-progress-decode pc pos)) '(9 11)) (< age 127))
    (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                    (s14-progress-domain (list 1 0 pc (1+ age) i j k ell pos limit)))
           :in-theory (e/d (unsigned-byte-p integer-range-p nth) (s14-progress-decode))
           :do-not-induct t))))

(defthmd s03-a-released-quiet-iterative-clock-before-retirement-advances-only-the-slot-age
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit))
       (code (car (s14-progress-decode pc pos))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (< age 127) (member-equal code '(9 11))
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (equal (s03-pre-head-saved-cursor next) after) (s14-progress-domain after)
           (equal (s03-head-contact "op" pre) code)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) 0))))
  :hints (("Goal"
           :use (s03-the-reference-iterative-cursor-steps-on-every-nonretiring-age
                 s03-incrementing-a-nonretiring-iterative-age-keeps-the-progress-domain
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (pin pins))
                 stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor)
           :in-theory (union-theories '(nth len true-listp member-equal car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
