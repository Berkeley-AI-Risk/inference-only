(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-measured-fault-cut-uses-the-binary-issue-and-store-contacts
  (let ((values (pairlis$ *s03-head-fault-dependencies*
                          (s03-measured-paths *s03-head-fault-input-paths* pre))))
    (and (equal (svex-env-lookup "issue" values) (s03-head-contact "issue" pre))
         (equal (svex-env-lookup "store" values) (s03-head-contact "store" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact svex-env-lookup svex-env-fix)))))

(local (defthmd s03-the-two-fault-checks-are-disabled-with-neither-issue-nor-retirement
  (implies (and (equal (svex-env-lookup "issue" values) 0)
                (equal (svex-env-lookup "store" values) 0))
    (equal (svexlist-eval *s03-head-fault-equations* values) '(0 0)))
  :hints (("Goal"
           :use ((:instance s260-specialized-expressions-denote
                            (xs *s03-head-fault-equations*) (bindings '(("issue" . 0) ("store" . 0)))
                            (env values)))
           :in-theory (union-theories '(s260-binding-agrees-p pairlis$ endp car-cons cdr-cons
                                        svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-quoted
                                        (:e s260-specialize-expressions) (:e equal)
                                        (:e svar-p) (:e svex-kind) (:e svex-quote->val))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-no-issue-and-no-store-disable-the-measured-fault-checks
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-head-contact "issue" pre) 0)
                  (equal (s03-head-contact "store" pre) 0))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use (s03-observed-core-fault-checks-use-the-measured-inputs
                 (:instance s03-the-measured-fault-cut-uses-the-binary-issue-and-store-contacts
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-two-fault-checks-are-disabled-with-neither-issue-nor-retirement
                            (values (pairlis$ *s03-head-fault-dependencies*
                                      (s03-measured-paths *s03-head-fault-input-paths* (mv-nth 1 (s03-work-edge env)))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(make-event
 (cons 'progn
   (loop$ for age in '(0 1) collect
     (let ((name (acl2::packn-pos (list 's03-the-reference-cursor-advances-its-intake-age- age)
                                 's03-no-issue-and-no-store-disable-the-measured-fault-checks)))
       `(local (fgl::def-fgl-thm ,name
          (let* ((cursor (list 1 0 pc ,age i j k ell pos limit))
                 (after (list 1 0 pc ,(1+ age) i j k ell pos limit)))
            (implies (and (unsigned-byte-p 8 pc) (< pc 98)
                          (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                          (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                          (s14-progress-domain cursor))
              (and (equal (cadr (s14-progress-row cursor 91)) after)
                   (s14-progress-domain after))))
          :rule-classes nil))))))

(defthm stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (after (list 1 0 pc (1+ age) i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (member-equal age '(0 1))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s03-head-contact "issue" pre) 0)
           (equal (s03-head-contact "store" pre) 0)
           (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
           (equal (s03-pre-head-saved-cursor next) after)
           (s14-progress-domain after))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 s03-the-reference-cursor-advances-its-intake-age-0
                 s03-the-reference-cursor-advances-its-intake-age-1
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance s03-no-issue-and-no-store-disable-the-measured-fault-checks
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (pins pin)))
           :in-theory (union-theories '(member-equal car-cons cdr-cons len true-listp nth
                                        (:e bitp) (:e unsigned-byte-p) (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
