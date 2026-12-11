(in-package "SV")
(include-book "source-pre-head-engine-wiring"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm s03-unequal-defined-words-compare-false
  (implies (and (integerp left) (integerp right) (not (equal left right)))
           (equal (3vec-== left right) 0))
  :hints (("Goal" :in-theory (enable 3vec-== 3vec-bitxor 3vec-bitnot 3vec-reduction-and
                                    4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local (defthm s03-a-false-operation-test-masks-even-an-unknown-strobe
  (and (equal (4vec-bitand 0 word) 0) (equal (4vec-bitand word 0) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand 3vec-fix
                                    4vec 4vec->upper 4vec->lower 2vec-p 2vec->val)))))

(local (defthmd s03-only-the-matching-operation-can-request-or-consume-an-iterative-engine
  (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 4 op)
                (not (equal op (s03-iterative-opcode engine))))
    (equal (svexlist-eval (s03-iterative-request-expressions engine)
                        (pairlis$ *s03-iterative-core-inputs* (list 1 0 issue store op arg0 arg1)))
           (if (equal engine :root)
               (list 1 0 0 (4vec-concat 45 arg0 0) 0)
             (list 1 0 0 (4vec-concat 64 arg0 0) (4vec-concat 64 arg1 0) 0))))
  :hints (("Goal" :cases ((eq engine :root))
           :in-theory (enable svexlist-eval svex-eval svex-apply svex-env-lookup
                              (:e s03-iterative-request-expressions)
                              s03-iterative-opcode member-equal 4vec-== 4vec-===
                              4vec-concat 4vec->upper 4vec->lower 4vec 3vec-fix
                              2vec-p 2vec->val bitops::loghead-identity)))))

(local (defthmd s03-the-iterative-control-tuple-is-the-measured-parent-contact-list
  (equal (s03-measured-paths *s03-iterative-core-input-paths* pre)
         (list (s03-head-contact "rst_n" pre) (s03-head-contact "cancel" pre)
               (s03-head-contact "issue" pre) (s03-head-contact "store" pre)
               (s03-head-contact "op" pre) (s03-head-contact "arg0" pre) (s03-head-contact "arg1" pre)))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthm stories260k-fit03-a-released-source-edge-delivers-no-request-or-consume-to-an-unselected-iterative-unit
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (op (s03-head-contact "op" pre))
       (arg0 (s03-head-contact "arg0" pre))
       (arg1 (s03-head-contact "arg1" pre)))
    (implies (and (member-eq engine '(:root :divider)) (unsigned-byte-p 4 op)
                  (not (equal op (s03-iterative-opcode engine)))
                  (equal (s03-head-contact "rst_n" pre) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-iterative-pre (s03-iterative-request-port-paths engine) env)
             (if (equal engine :root)
                 (list 1 0 0 (4vec-concat 45 arg0 0) 0)
               (list 1 0 0 (4vec-concat 64 arg0 0) (4vec-concat 64 arg1 0) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-physical-iterative-requests-consumption-and-operands-come-from-the-measured-core
                 (:instance s03-the-iterative-control-tuple-is-the-measured-parent-contact-list
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-only-the-matching-operation-can-request-or-consume-an-iterative-engine
                            (op (s03-head-contact "op" (mv-nth 1 (s03-work-edge env))))
                            (issue (s03-head-contact "issue" (mv-nth 1 (s03-work-edge env))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge env))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge env))))
                            (arg1 (s03-head-contact "arg1" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
