(in-package "SV")
(include-book "source-pre-head-issue-destination-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defun s03-issue-address-domain-rows-agree-p (count pos)
  (if (zp count)
      t
    (let* ((pc (1- count))
           (table (svexlist-eval (nth pc *s14-hardware-table*) (list (cons "pos" pos))))
           (cursor (s14-progress-decode pc pos)))
      (and (equal (nth 3 table) (nth 3 cursor))
           (equal (nth 4 table) (nth 4 cursor))
           (equal (nth 5 table) (nth 5 cursor))
           (s03-issue-address-domain-rows-agree-p (1- count) pos))))))

(local (defun s03-address-domain-positions-agree-p (count)
  (if (zp count)
      t
    (and (s03-issue-address-domain-rows-agree-p 98 (1- count))
         (s03-address-domain-positions-agree-p (1- count))))))

(local (defthmd s03-address-domain-tables-agree-on-each-checked-position
  (implies (and (natp pos) (< pos (nfix count)) (s03-address-domain-positions-agree-p count))
    (s03-issue-address-domain-rows-agree-p 98 pos))
  :hints (("Goal" :induct (s03-address-domain-positions-agree-p count)
           :in-theory (e/d (s03-address-domain-positions-agree-p)
                           (s03-issue-address-domain-rows-agree-p))))))

(local (defthmd s03-the-issue-address-domain-rows-agree-at-each-checked-site
  (let ((table (svexlist-eval (nth pc *s14-hardware-table*) (list (cons "pos" pos))))
        (cursor (s14-progress-decode pc pos)))
    (implies (and (natp pc) (< pc (nfix count)) (s03-issue-address-domain-rows-agree-p count pos))
      (and (equal (nth 3 table) (nth 3 cursor))
           (equal (nth 4 table) (nth 4 cursor))
           (equal (nth 5 table) (nth 5 cursor)))))
  :hints (("Goal" :induct (s03-issue-address-domain-rows-agree-p count pos)
           :in-theory (e/d (s03-issue-address-domain-rows-agree-p)
                           (s14-progress-decode svexlist-eval nth))))))

(local (defthmd s03-a-legal-pre-head-cursor-satisfies-the-reference-address-domain-with-zero-indexed-operands
  (implies (and (< pc 98) (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (s14-in-address-domain pc i j k ell pos 0 0))
  :hints (("Goal"
           :use ((:instance s03-address-domain-tables-agree-on-each-checked-position (count 128))
                 (:instance s03-the-issue-address-domain-rows-agree-at-each-checked-site (count 98)))
           :in-theory (e/d (s14-progress-domain s14-in-address-domain
                            unsigned-byte-p integer-range-p nfix natp
                            (:e s03-address-domain-positions-agree-p))
                           (s14-progress-decode svexlist-eval take nth
                            s03-address-domain-positions-agree-p s03-issue-address-domain-rows-agree-p))
           :do-not-induct t))))

(local (defthmd s03-both-address-environments-supply-the-same-destination-cursor-values
  (equal (svex-env-extract '("ii" "jj" "kk" "ell" "pos")
                          (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
         (svex-env-extract '("ii" "jj" "kk" "ell" "pos")
                          (pairlis$ '("ii" "jj" "kk" "ell" "pos" "token_operand" "arg0")
                                    (list i j k ell pos 0 0))))
  :hints (("Goal"
           :in-theory (e/d (s03-reference-scratch-address-environment svex-env-extract
                            svex-env-fastlookup svex-env-lookup-of-cons-split)
                           (svex-env-lookup))))))

(defthmd s03-the-issue-write-address-equation-denotes-the-flat-reference-destination
  (b* ((form (s03-pre-head-issue-write-address-form pc))
       (insn (nth pc *s14-pc-insns*))
       (dst (acl2::tp-address (cadr insn) (acl2::s03-numbered-site-index-environment i j k ell pos))))
    (implies (and (natp pc) (< pc 98) (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                  (s03-pre-head-issue-write-path pc))
      (equal (svex-eval form (s03-reference-scratch-address-environment pc i j k ell pos token arg0))
             (s14-flat-address dst))))
  :hints (("Goal"
           :use (s03-a-legal-pre-head-cursor-satisfies-the-reference-address-domain-with-zero-indexed-operands
                 s03-the-issue-write-address-expression-is-the-checked-reference-row-and-uses-only-cursor-coordinates
                 s03-both-address-environments-supply-the-same-destination-cursor-values
                 (:instance s260-source-address-table-refines-every-reference-read-and-write-address
                            (token 0) (arg0 0))
                 (:instance svex-eval-extract-var-superset
                            (x (s03-pre-head-issue-write-address-form pc))
                            (vars '("ii" "jj" "kk" "ell" "pos"))
                            (env (s03-reference-scratch-address-environment pc i j k ell pos token arg0)))
                 (:instance svex-eval-extract-var-superset
                            (x (s03-pre-head-issue-write-address-form pc))
                            (vars '("ii" "jj" "kk" "ell" "pos"))
                            (env (pairlis$ '("ii" "jj" "kk" "ell" "pos" "token_operand" "arg0")
                                            (list i j k ell pos 0 0)))))
           :in-theory (union-theories '(s14-instruction-addresses-ok s03-pre-head-issue-write-path
                                        acl2::s03-numbered-site-index-environment (:e svarlist-fix) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-physical-pre-head-issue-address-is-the-exact-flat-reference-destination
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (path (s03-pre-head-issue-write-path pc))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (dst (acl2::tp-address (cadr (nth pc *s14-pc-insns*))
                              (acl2::s03-numbered-site-index-environment i j k ell pos))))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) path (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-pin path observed-pre) (s14-flat-address dst))))
  :hints (("Goal"
           :use (s03-a-progress-cursor-has-natural-cache-coordinates
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (common (s260-source-configuration)))
                 (:instance s03-the-observer-issue-address-reads-the-compiled-reference-equation-on-the-actual-work-clock
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-issue-write-address-equation-denotes-the-flat-reference-destination
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                      (s03-source-edge-environment prior pin (s260-source-configuration))))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                      (s03-source-edge-environment prior pin (s260-source-configuration))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-reference-scratch-address-environment (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
