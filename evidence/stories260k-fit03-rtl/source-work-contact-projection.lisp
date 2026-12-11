(in-package "SV")
(include-book "source-work-edges"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-extract-preserves-the-listed-contact-values
  (implies (subsetp-equal (s03-output-keys paths) (svarlist-fix keys))
    (equal (s03-measured-paths paths (svex-env-extract keys values))
           (s03-measured-paths paths values)))
  :hints (("Goal"
           :induct (s03-measured-paths paths values)
           :in-theory (enable s03-measured-paths s03-output-keys svex-env-lookup-of-svex-env-extract)))))

(local (defthmd s03-known-source-contacts-are-in-the-source-projection
  (implies (s03-known-measured-paths-p paths (cadr *s03-machine*))
    (subsetp-equal (s03-output-keys paths)
                   (svarlist-fix (svex-alist-keys (cadr *s03-machine*)))))
  :hints (("Goal"
           :induct (s03-output-keys paths)
           :in-theory (enable s03-output-keys s03-known-measured-paths-p
                              svex-lookup acl2::alist-keys-member-hons-assoc-equal)))))

(defthmd s03-measuring-existing-paths-is-independent-of-the-expanded-source-probe-list
  (implies (s03-known-measured-paths-p paths (cadr *s03-machine*))
    (equal (s03-measured-paths paths (svex-alist-eval *s03-work-probe-equations* env))
           (s03-measured-paths paths (svex-alist-eval (cadr *s03-machine*) env))))
  :hints (("Goal"
           :use (s03-work-observations-agree-with-existing-source-contacts
                 s03-known-source-contacts-are-in-the-source-projection
                 (:instance s03-extract-preserves-the-listed-contact-values
                            (keys (svex-alist-keys (cadr *s03-machine*)))
                            (values (svex-alist-eval *s03-work-probe-equations* env))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
  (implies (s03-known-measured-paths-p paths (cadr *s03-machine*))
    (and (equal (s03-measured-paths paths (mv-nth 1 (s03-work-edge env)))
                (s03-measured-paths paths (mv-nth 1 (s03-source-edge env))))
         (equal (s03-measured-paths paths (mv-nth 2 (s03-work-edge env)))
                (s03-measured-paths paths (mv-nth 2 (s03-source-edge env))))))
  :hints (("Goal"
           :use ((:instance s03-measuring-existing-paths-is-independent-of-the-expanded-source-probe-list
                            (env (acons "clk" 0 env)))
                 (:instance s03-measuring-existing-paths-is-independent-of-the-expanded-source-probe-list
                            (env (s03-engine-rising-env env))))
           :in-theory (union-theories '(s03-work-edge s03-source-edge mv-nth (:e zp) (:e binary-+)
                                       car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
