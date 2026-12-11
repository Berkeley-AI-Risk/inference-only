(in-package "SV")
(include-book "sampler-row-four-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-evaluate-sampler-row-store (index word env)
  (svex-eval (s03-sampler-row-store-expression index word) env))

(defthmd s03-sampler-row-store-denotes-the-selected-part-install
  (let ((address (svex-eval index env))
        (packed (svex-env-lookup (make-svar :name "rows" :delay 1) env))
        (data (svex-eval word env)))
    (implies (unsigned-byte-p 9 address)
      (equal (s03-evaluate-sampler-row-store index word env)
             (4vec-concat 20480
                          (4vec-part-install (s03-sampler-row-lsb address) 40 packed data)
                          0))))
  :hints (("Goal"
           :in-theory (e/d (s03-evaluate-sampler-row-store s03-sampler-row-store-expression
                            svex-eval svex-kind svex-call->fn svex-call->args svex-var->name svex-quote->val
                            svex-apply 4vec-times 4vec-minus 2vec 2vec-p 2vec->val
                            4vec 4vec-concat 4vec->upper 4vec->lower s03-sampler-row-lsb)
                           (4vec-part-install loghead logapp)))))

(local (defthmd s03-row-width-select-ignores-packed-bits-above-memory
  (implies (and (unsigned-byte-p 9 row) (4vec-p packed))
    (equal (4vec-part-select (s03-sampler-row-lsb row) 40 (4vec-concat 20480 packed 0))
           (4vec-part-select (s03-sampler-row-lsb row) 40 packed)))
  :hints (("Goal" :in-theory (e/d (s03-four-state-row-select-is-two-integer-slices
                                   4vec-concat 4vec->upper 4vec->lower 4vec-p
                                   unsigned-byte-p integer-range-p)
                                  (4vec-part-select))))))

(defthm stories260k-fit03-compiled-row-update-returns-the-new-row-and-holds-all-others
  (let ((address (svex-eval index env))
        (packed (svex-env-lookup (make-svar :name "rows" :delay 1) env))
        (data (svex-eval word env)))
    (implies (and (unsigned-byte-p 9 address) (unsigned-byte-p 9 query))
      (equal (4vec-part-select (s03-sampler-row-lsb query) 40
                               (s03-evaluate-sampler-row-store index word env))
             (if (equal query address) (4vec-concat 40 data 0)
               (4vec-part-select (s03-sampler-row-lsb query) 40 packed)))))
  :hints (("Goal"
           :use (s03-sampler-row-store-denotes-the-selected-part-install
                 (:instance stories260k-fit03-four-state-sampler-row-update-preserves-every-other-row
                            (read-addr query) (write-addr (svex-eval index env))
                            (packed (svex-env-lookup (make-svar :name "rows" :delay 1) env))
                            (data (svex-eval word env))))
           :in-theory (e/d (s03-row-width-select-ignores-packed-bits-above-memory)
                           (s03-sampler-row-lsb 4vec-part-select 4vec-part-install 4vec-concat))))
  :rule-classes nil)
