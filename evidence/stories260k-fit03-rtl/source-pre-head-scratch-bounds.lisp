(in-package "SV")
(include-book "source-pre-head-scratch-transitions"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-progress/cursor-progress" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-ordinary-scratch-controls-fit-p (row controls)
  (b* (((list & & depth abits) row)
       ((list readp read-address writep write-address) controls))
    (and (bitp readp) (bitp writep)
         (implies (equal readp 1)
           (and (unsigned-byte-p abits read-address) (< read-address depth)))
         (implies (equal writep 1)
           (and (unsigned-byte-p abits write-address) (< write-address depth))))))

(local (defun s03-ordinary-scratch-row-addresses-fit-p (rows pc age live store bindings)
  (if (endp rows) t
    (and (s03-ordinary-scratch-controls-fit-p (car rows)
           (s03-pre-head-ordinary-scratch-controls (car rows) pc age live store bindings))
         (s03-ordinary-scratch-row-addresses-fit-p (cdr rows) pc age live store bindings)))))

(local (defthmd s03-array-listed-in-the-checked-vector-has-fitting-selected-addresses
  (implies (and (member-equal row rows) (s03-ordinary-scratch-row-addresses-fit-p rows pc age live store bindings))
    (s03-ordinary-scratch-controls-fit-p row (s03-pre-head-ordinary-scratch-controls row pc age live store bindings)))
  :hints (("Goal"
           :induct (s03-ordinary-scratch-row-addresses-fit-p rows pc age live store bindings)
           :in-theory (union-theories '(s03-ordinary-scratch-row-addresses-fit-p member-equal
                                        (:induction s03-ordinary-scratch-row-addresses-fit-p))
                                      (theory 'minimal-theory))))))

(local (defund s03-the-reference-scratch-row-ignores-the-indexed-arithmetic-operands-p (pc)
  (subsetp-equal (svexlist-vars (cddr (s03-pre-head-reference-address-words pc)))
                 '("pc" "ii" "jj" "kk" "ell" "pos"))))

(local (defun s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p (count)
  (if (zp count) t
    (and (s03-the-reference-scratch-row-ignores-the-indexed-arithmetic-operands-p (1- count))
         (s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p (1- count))))))

(local (defthmd s03-ordinary-addresses-are-independent-of-token-and-alu-data-at-each-pre-head-site
  (s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p 98)
  :hints (("Goal" :in-theory (union-theories '((:e s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-specializing-an-ordinary-reference-address-row-selects-an-independent-vector
  (implies (and (natp pc) (< pc (nfix count))
                (s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p count))
    (s03-the-reference-scratch-row-ignores-the-indexed-arithmetic-operands-p pc))
  :hints (("Goal" :induct (s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p count)
           :in-theory (enable s03-the-reference-scratch-rows-ignore-the-indexed-arithmetic-operands-p)))))

(defund s03-reference-scratch-address-environment (pc i j k ell pos token arg0)
  (pairlis$ *s260-address-variables* (list pc i j k ell pos token arg0)))

(local (defthmd s03-the-address-environment-extract-keeps-only-cursor-words
  (equal (svex-env-extract '("pc" "ii" "jj" "kk" "ell" "pos")
           (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
         (svex-env-extract '("pc" "ii" "jj" "kk" "ell" "pos")
           (s03-reference-scratch-address-environment pc i j k ell pos 0 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-scratch-address-environment svex-env-extract
                            svex-env-fastlookup svex-env-lookup-of-cons-split)
                           (svex-env-lookup))))))

(local (defthmd s03-ordinary-address-vector-evaluates-independently-of-indexed-arithmetic-operands
  (implies (and (natp pc) (< pc 98))
    (equal (svexlist-eval (cddr (s03-pre-head-reference-address-words pc))
                          (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
           (svexlist-eval (cddr (s03-pre-head-reference-address-words pc))
                          (s03-reference-scratch-address-environment pc i j k ell pos 0 0))))
  :hints (("Goal"
           :use (s03-ordinary-addresses-are-independent-of-token-and-alu-data-at-each-pre-head-site
                 (:instance s03-specializing-an-ordinary-reference-address-row-selects-an-independent-vector (count 98))
                 s03-the-address-environment-extract-keeps-only-cursor-words
                 (:instance svexlist-eval-extract-var-superset
                            (x (cddr (s03-pre-head-reference-address-words pc)))
                            (vars '("pc" "ii" "jj" "kk" "ell" "pos"))
                            (env (s03-reference-scratch-address-environment pc i j k ell pos token arg0)))
                 (:instance svexlist-eval-extract-var-superset
                            (x (cddr (s03-pre-head-reference-address-words pc)))
                            (vars '("pc" "ii" "jj" "kk" "ell" "pos"))
                            (env (s03-reference-scratch-address-environment pc i j k ell pos 0 0))))
           :in-theory (union-theories '(s03-the-reference-scratch-row-ignores-the-indexed-arithmetic-operands-p
                                        (:e svarlist-fix) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-ordinary-array-address-names-skip-the-weight-and-tape-addresses
  (b* (((list & & ra & wa &) (s260-array-port-paths (car row)))
       (paths (s03-pre-head-measured-address-paths)))
    (implies (member-equal row *s260-local-arrays*)
      (and (not (equal ra (car paths))) (not (equal ra (cadr paths)))
           (not (equal wa (car paths))) (not (equal wa (cadr paths))))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s03-pre-head-measured-address-paths)
                                        (:e s260-array-port-paths) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-selecting-an-ordinary-address-vector-field-skips-the-two-leading-non-scratch-words
  (implies (and (not (equal path (car paths))) (not (equal path (cadr paths)))
                (equal (cddr a) (cddr b)))
    (equal (s03-field-of-ordered-observation path paths a)
           (s03-field-of-ordered-observation path paths b)))
  :hints (("Goal"
           :expand ((s03-field-of-ordered-observation path paths a)
                    (s03-field-of-ordered-observation path paths b)
                    (s03-field-of-ordered-observation path (cdr paths) (cdr a))
                    (s03-field-of-ordered-observation path (cdr paths) (cdr b)))
           :in-theory (union-theories '(endp atom) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-dropping-two-evaluated-addresses-matches-evaluation-after-dropping-two-forms
  (equal (cddr (svexlist-eval words bindings)) (svexlist-eval (cddr words) bindings))
  :hints (("Goal"
           :cases ((not (consp words)) (not (consp (cdr words))))
           :in-theory (enable svexlist-eval)))))

(defthmd s03-ordinary-pre-head-scratch-controls-only-depend-on-the-canonical-cursor-and-strobes
  (implies (and (member-equal row *s260-local-arrays*) (natp pc) (< pc 98))
    (equal (s03-pre-head-ordinary-scratch-controls row pc age live store
             (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
           (s03-pre-head-ordinary-scratch-controls row pc age live store
             (s03-reference-scratch-address-environment pc i j k ell pos 0 0))))
  :hints (("Goal"
           :use (s03-ordinary-address-vector-evaluates-independently-of-indexed-arithmetic-operands
                 s03-ordinary-array-address-names-skip-the-weight-and-tape-addresses
                 (:instance s03-selecting-an-ordinary-address-vector-field-skips-the-two-leading-non-scratch-words
                            (paths (s03-pre-head-measured-address-paths))
                            (path (caddr (s260-array-port-paths (car row))))
                            (a (svexlist-eval (s03-pre-head-reference-address-words pc)
                                             (s03-reference-scratch-address-environment pc i j k ell pos token arg0)))
                            (b (svexlist-eval (s03-pre-head-reference-address-words pc)
                                             (s03-reference-scratch-address-environment pc i j k ell pos 0 0))))
                 (:instance s03-selecting-an-ordinary-address-vector-field-skips-the-two-leading-non-scratch-words
                            (paths (s03-pre-head-measured-address-paths))
                            (path (car (cddddr (s260-array-port-paths (car row)))))
                            (a (svexlist-eval (s03-pre-head-reference-address-words pc)
                                             (s03-reference-scratch-address-environment pc i j k ell pos token arg0)))
                            (b (svexlist-eval (s03-pre-head-reference-address-words pc)
                                             (s03-reference-scratch-address-environment pc i j k ell pos 0 0)))))
           :in-theory (union-theories '(s03-pre-head-ordinary-scratch-controls
                                        s03-dropping-two-evaluated-addresses-matches-evaluation-after-dropping-two-forms
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defun s03-scratch-address-bounds-event-name (count)
  (acl2::packn-pos (list 's03-ordinary-scratch-checked-below-pc- count) 's03-scratch-address-bounds-event-name)))

(local (defun s03-scratch-address-bounds-events (count)
  (if (zp count) nil
    (b* ((site (1- count))
         (site-name (acl2::packn-pos (list 's03-ordinary-scratch-checked-pc- site) 's03-scratch-address-bounds-event-name)))
      (list*
       `(local (defthm ,(s03-scratch-address-bounds-event-name count)
                 (implies (and (natp pc) (< pc ,count)
                               (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                               (bitp live) (bitp store))
                   (s03-ordinary-scratch-row-addresses-fit-p *s260-local-arrays* pc age live store
                     (s03-reference-scratch-address-environment pc i j k ell pos 0 0)))
                 :hints (("Goal"
                          :cases ((equal pc ,site))
                          :use (,site-name ,@(if (zp site) nil (list (s03-scratch-address-bounds-event-name site))))
                          :in-theory (union-theories '(natp (:e <)) (theory 'minimal-theory))
                          :do-not-induct t))
                 :rule-classes nil))
       `(local (fgl::def-fgl-thm ,site-name
                 (implies (and (s14-progress-domain (list 1 0 ,site age i j k ell pos limit))
                               (bitp live) (bitp store))
                   (s03-ordinary-scratch-row-addresses-fit-p *s260-local-arrays* ,site age live store
                     (s03-reference-scratch-address-environment ,site i j k ell pos 0 0)))
                 :rule-classes nil))
       (s03-scratch-address-bounds-events site))))))

(make-event (cons 'progn (reverse (s03-scratch-address-bounds-events 98))))

(defthm stories260k-fit03-a-legal-pre-head-cursor-bounds-every-active-ordinary-scratch-address
  (implies (and (member-equal row *s260-local-arrays*) (natp pc) (< pc 98)
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                (bitp live) (bitp store))
    (s03-ordinary-scratch-controls-fit-p row
      (s03-pre-head-ordinary-scratch-controls row pc age live store
        (s03-reference-scratch-address-environment pc i j k ell pos token arg0))))
  :hints (("Goal"
           :use (s03-ordinary-scratch-checked-below-pc-98
                 (:instance s03-array-listed-in-the-checked-vector-has-fitting-selected-addresses
                            (rows *s260-local-arrays*)
                            (bindings (s03-reference-scratch-address-environment pc i j k ell pos 0 0)))
                 s03-ordinary-pre-head-scratch-controls-only-depend-on-the-canonical-cursor-and-strobes)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
