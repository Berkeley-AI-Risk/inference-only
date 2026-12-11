(in-package "SV")
(include-book "source-pre-head-cache-address-split"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-a-released-cache-plane-has-a-binary-half-and-a-word-bit
  (implies (member-equal prefix (s260-cache-planes))
    (and (bitp (nth 2 prefix))
         (unsigned-byte-p 4 (nth 4 prefix))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s260-cache-planes) (:e nth)
                                        (:e bitp) (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthm s03-a-nonnegative-cache-port-literal-evaluates-to-itself
  (equal (svex-eval (nfix value) env) (nfix value))
  :hints (("Goal"
           :in-theory (enable svex-eval svex-kind svex-quote->val 4vec-fix)))))

(local (defthmd s03-a-cache-bus-recipe-evaluates-the-gated-primitive-ports
  (let ((half (nfix (nth 2 prefix)))
        (bit (nfix (nth 4 prefix)))
        (values (list we re wa ra result q)))
    (equal (take 5 (svexlist-eval (s03-cache-plane-bus-recipe prefix)
                                 (pairlis$ *s03-cache-plane-bus-keys* values)))
           (list (4vec-bitand (4vec-concat 1 we 0) (4vec-== (4vec-part-select 14 1 wa) half))
                 (4vec-bitand (4vec-concat 1 re 0) (4vec-== (4vec-part-select 14 1 ra) half))
                 (4vec-concat 14 wa 0) (4vec-concat 14 ra 0)
                 (4vec-part-select bit 1 result))))
  :hints (("Goal"
           :in-theory (e/d (s03-cache-plane-bus-recipe svexlist-eval svex-eval svex-apply
                            svex-env-lookup svex-env-fastlookup take nth)
                           (4vec-bitand 4vec-== 4vec-concat 4vec-part-select))
           :do-not-induct t))))

(defthmd s03-the-configured-cache-bus-splits-active-addresses-and-extracts-the-write-data-bit
  (b* ((half (nth 2 prefix))
       (bit (nth 4 prefix))
       (args (take 5 (svexlist-eval (s03-cache-plane-bus-recipe prefix)
                                   (pairlis$ *s03-cache-plane-bus-keys* (list we re wa ra result q)))))
       (wp (s03-cache-plane-half-enabled we wa half))
       (rp (s03-cache-plane-half-enabled re ra half)))
    (implies (and (member-equal prefix (s260-cache-planes))
                  (bitp we) (bitp re)
                  (implies (equal we 1) (unsigned-byte-p 15 wa))
                  (implies (equal re 1) (unsigned-byte-p 15 ra)))
      (and (equal args (list wp rp (4vec-concat 14 wa 0) (4vec-concat 14 ra 0)
                             (4vec-part-select bit 1 result)))
           (bitp wp) (bitp rp)
           (implies (equal wp 1)
             (and (equal (4vec-concat 14 wa 0) (loghead 14 wa))
                  (unsigned-byte-p 14 (4vec-concat 14 wa 0))))
           (implies (equal rp 1)
             (and (equal (4vec-concat 14 ra 0) (loghead 14 ra))
                  (unsigned-byte-p 14 (4vec-concat 14 ra 0)))))))
  :hints (("Goal"
           :use (s03-a-released-cache-plane-has-a-binary-half-and-a-word-bit
                 s03-a-cache-bus-recipe-evaluates-the-gated-primitive-ports
                 (:instance s03-the-split-cache-enable-is-defined-whenever-its-logical-address-is-defined
                            (enable we) (address wa) (half (nth 2 prefix)))
                 (:instance s03-the-split-cache-enable-is-defined-whenever-its-logical-address-is-defined
                            (enable re) (address ra) (half (nth 2 prefix))))
           :in-theory (union-theories '(s03-cache-plane-half-enabled bitp unsigned-byte-p integer-range-p
                                        natp nfix (:e equal) (:e <) (:e expt))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
