(in-package "SV")
(include-book "source-pre-probe-cut"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-bank-access" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "centaur/sv/svtv/decomp" :dir :system)

; The synchronous exponential request has its own child-port certificate.
(defconst *s03-pre-head-bank-strobe-count* (1- (len (s260-access-outputs))))
(defconst *s03-pre-head-bank-strobe-paths* (take *s03-pre-head-bank-strobe-count* (s260-access-outputs)))
(defconst *s03-pre-head-bank-strobe-input-paths* (s260-access-input-paths))

(local (defund s03-pre-head-bank-strobe-forms ()
  (take *s03-pre-head-bank-strobe-count* (s260-access-expressions))))

(local (defthmd s03-the-physical-fit03-bank-strobes-implement-the-checked-decoder-equations
  (s03-pre-probe-cut-p *s260-access-locals* *s03-pre-head-bank-strobe-input-paths*
                      *s03-pre-head-bank-strobe-paths* (s03-pre-head-bank-strobe-forms))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p) (:e s03-pre-head-bank-strobe-forms))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-strobe-vector-covers-every-modelled-port-except-the-exponential-child
  (<= *s03-pre-head-bank-strobe-count* (len (s260-access-expressions)))
  :hints (("Goal"
           :in-theory (union-theories '((:e s260-access-expressions) (:e len) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-four-strobe-input-words-form-the-checked-access-environment
  (equal (pairlis$ *s260-access-locals* (list pc age live store))
         (s260-access-evaluation-env pc age live store))
  :hints (("Goal"
           :in-theory (union-theories '(s260-access-evaluation-env pairlis$ car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-measured-pre-head-memory-strobes-are-the-reference-instructions-read-and-write-flags
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (contract (s14-contract-flags pc age live store)))
    (implies (and (natp pc) (< pc 98) (unsigned-byte-p 7 age) (bitp live) (bitp store)
                  (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre)
                         (list pc age live store)))
      (equal (s03-measured-paths *s03-pre-head-bank-strobe-paths* pre)
             (take *s03-pre-head-bank-strobe-count* (s260-real-bank-flags *s14-model-banks* contract)))))
  :hints (("Goal"
           :use (s03-the-physical-fit03-bank-strobes-implement-the-checked-decoder-equations
                 s03-the-strobe-vector-covers-every-modelled-port-except-the-exponential-child
                 s03-the-four-strobe-input-words-form-the-checked-access-environment
                 s260-access-operating-row s260-reference-access-result
                 (:instance svexlist-eval-of-take
                            (n *s03-pre-head-bank-strobe-count*) (x (s260-access-expressions))
                            (env (s260-access-evaluation-env pc age live store)))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s260-access-locals*) (inputs *s03-pre-head-bank-strobe-input-paths*)
                            (outputs *s03-pre-head-bank-strobe-paths*) (expressions (s03-pre-head-bank-strobe-forms))))
           :in-theory (union-theories '(s03-pre-head-bank-strobe-forms natp (:e nfix) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
