(in-package "SV")
(include-book "source-pre-head-issue-destination-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-reference-keys"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-issue-write-path-selects-its-measured-word
  (implies (member-equal path paths)
    (equal (s03-field-of-ordered-observation path paths (s03-measured-paths paths pre))
           (s260-pin path pre)))
  :hints (("Goal" :induct (s03-measured-paths paths pre)
           :in-theory (e/d (s03-field-of-ordered-observation s03-measured-paths s260-pin member-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-selecting-an-issue-address-from-a-bounded-vector-commutes-with-evaluation
  (implies (and (equal (len paths) (len forms)) (member-equal path paths))
    (equal (s03-field-of-ordered-observation path paths (svexlist-eval forms env))
           (svex-eval (s03-field-of-ordered-observation path paths forms) env)))
  :hints (("Goal" :induct (s03-field-of-ordered-observation path paths forms)
           :in-theory (e/d (s03-field-of-ordered-observation member-equal svexlist-eval len)
                           (svex-eval))))))

(local (defund s03-issue-write-address-forms-match-p (pc)
  (and (equal (len (s03-pre-head-reference-address-words pc)) (len (s03-pre-head-measured-address-paths)))
       (implies (s03-pre-head-issue-write-path pc)
         (let ((form (s03-pre-head-issue-write-address-form pc))
               (bank (caadr (nth pc *s14-pc-insns*))))
           (and (equal form (caddr (assoc-equal bank (nth pc *s14-address-rows*))))
                (subsetp-equal (svex-vars form) '("ii" "jj" "kk" "ell" "pos"))))))))

(local (defun s03-issue-write-address-table-matches-p (count)
  (if (zp count) t
    (and (s03-issue-write-address-forms-match-p (1- count))
         (s03-issue-write-address-table-matches-p (1- count))))))

(local (defthmd s03-checking-issue-address-rows-covers-each-smaller-site
  (implies (and (natp pc) (< pc (nfix count)) (s03-issue-write-address-table-matches-p count))
    (s03-issue-write-address-forms-match-p pc))
  :hints (("Goal" :induct (s03-issue-write-address-table-matches-p count)
           :in-theory (e/d (s03-issue-write-address-table-matches-p)
                           (s03-issue-write-address-forms-match-p))))))

(defthmd s03-the-issue-write-address-expression-is-the-checked-reference-row-and-uses-only-cursor-coordinates
  (implies (and (natp pc) (< pc 98))
    (and (equal (len (s03-pre-head-reference-address-words pc)) (len (s03-pre-head-measured-address-paths)))
         (implies (s03-pre-head-issue-write-path pc)
           (let ((form (s03-pre-head-issue-write-address-form pc))
                 (bank (caadr (nth pc *s14-pc-insns*))))
             (and (equal form (caddr (assoc-equal bank (nth pc *s14-address-rows*))))
                  (subsetp-equal (svex-vars form) '("ii" "jj" "kk" "ell" "pos")))))))
  :hints (("Goal"
           :use ((:instance s03-checking-issue-address-rows-covers-each-smaller-site (count 98)))
           :in-theory (union-theories '(s03-issue-write-address-forms-match-p
                                        (:e s03-issue-write-address-table-matches-p) (:e nfix))
                                      (theory 'minimal-theory)))))

(local (defthmd s03-the-issue-port-projection-is-preserved-outside-an-added-probe-inventory
  (implies (not (member-equal (make-svar :name path) (svex-alist-keys equations)))
    (equal (s260-pin path (append (svex-alist-eval equations env) pre))
           (s260-pin path pre)))
  :hints (("Goal"
           :in-theory (e/d (s260-pin svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                            svex-lookup acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-env-boundp svex-alist-eval svex-alist-keys))))))

(local (defthmd s03-an-issue-write-port-outside-the-overlay-is-unchanged-in-the-observer
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (not (member-equal (make-svar :name path)
                                (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
      (equal (s260-pin path observed-pre) (s260-pin path pre))))
  :hints (("Goal"
           :use ((:instance s03-the-issue-port-projection-is-preserved-outside-an-added-probe-inventory
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env))
                            (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-observer-issue-address-reads-the-compiled-reference-equation-on-the-actual-work-clock
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (pc (s03-head-contact "pc" pre))
       (path (s03-pre-head-issue-write-path pc)))
    (implies (and (natp pc) (< pc 98) path)
      (equal (s260-pin path observed-pre)
             (svex-eval (s03-pre-head-issue-write-address-form pc) (s03-pre-head-address-bindings pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
                 (:instance s03-the-issue-destination-address-port-is-an-original-work-probe-at-each-pre-head-site
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-issue-write-address-expression-is-the-checked-reference-row-and-uses-only-cursor-coordinates
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-an-issue-write-port-outside-the-overlay-is-unchanged-in-the-observer
                            (path (s03-pre-head-issue-write-path (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-the-issue-write-path-selects-its-measured-word
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (path (s03-pre-head-issue-write-path (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                            (paths (s03-pre-head-measured-address-paths)))
                 (:instance s03-selecting-an-issue-address-from-a-bounded-vector-commutes-with-evaluation
                            (path (s03-pre-head-issue-write-path (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                            (paths (s03-pre-head-measured-address-paths))
                            (forms (s03-pre-head-reference-address-words (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env)))))
                            (env (s03-pre-head-address-bindings (mv-nth 1 (s03-work-edge env))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-pre-head-issue-write-address-form (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
