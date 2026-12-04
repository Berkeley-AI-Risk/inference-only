(in-package "SV")

(include-book "native-original-decode-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-fetch-model" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil)
(include-book "native-effect-fetch-values" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "registered-rom-operand" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (acl2::set-slow-alist-action nil))

(defund s14-fetch-literal-live-decode (pc i j k ell pos)
  (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                    (acl2::m5d-pc-index pc ell pos i j k)))

(local
 (defthmd s14-fetch-lookup-indices-are-the-issued-rom-indices
   (equal (s14-scratch-logical-counter-inputs (list pc i j k ell pos))
          (s14-issued-rom-index i j k ell pos))
   :hints (("Goal" :in-theory (enable s14-scratch-logical-counter-inputs
                                      s14-issued-rom-index nth)))))

(defthmd s14-fetch-literal-decode-uses-the-issued-instruction-and-indices
  (let ((decoded (s14-fetch-literal-live-decode pc i j k ell pos)))
    (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
      (and (equal (car decoded) (nth pc *s14-pc-insns*))
           (s14-scratch-two-counter-envs-match
             (s14-issued-rom-index i j k ell pos) (cadr decoded)))))
  :hints (("Goal"
    :use s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
    :in-theory (union-theories '(s14-fetch-literal-live-decode s14-fetch-lookup-indices-are-the-issued-rom-indices)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-certified-model-code-uses-the-five-literal-counters
   (and (s14-scratch-code-uses-real-counters *s14-pc-insns*)
        (equal (len *s14-pc-insns*) 104))
   :hints (("Goal" :in-theory (union-theories '((:e s14-scratch-code-uses-real-counters) (:e len))
                          (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-template-instruction-is-in-the-checked-code
   (implies (and (natp pc) (< pc (len code)) (s14-scratch-code-uses-real-counters code))
     (s14-scratch-operands-use-real-counters (cdr (nth pc code))))
   :hints (("Goal" :induct (nth pc code)
     :in-theory (enable s14-scratch-code-uses-real-counters nth)))))

(local
 (defthmd s14-fetch-an-addressed-argument-in-checked-operands-uses-the-counters
   (implies (and (s14-scratch-operands-use-real-counters args) (member-equal arg args))
     (s14-scratch-address-uses-real-counters arg))
   :hints (("Goal" :induct (len args)
     :in-theory (e/d (s14-scratch-operands-use-real-counters member-equal)
                    (s14-scratch-address-uses-real-counters))))))

(local
 (defthmd s14-fetch-member-of-operand-tail-is-listed
   (implies (member-equal arg (cdr args)) (member-equal arg args))
   :hints (("Goal" :expand ((member-equal arg args))))))

(local
 (defthmd s14-fetch-template-member-uses-the-folded-counters
   (implies (and (natp pc) (< pc (len code)) (s14-scratch-code-uses-real-counters code)
                 (member-equal arg (cddr (nth pc code))))
     (s14-scratch-address-uses-real-counters arg))
   :hints (("Goal"
     :use (s14-fetch-template-instruction-is-in-the-checked-code
           (:instance s14-fetch-an-addressed-argument-in-checked-operands-uses-the-counters
                    (args (cdr (nth pc code))))
          (:instance s14-fetch-member-of-operand-tail-is-listed (args (cdr (nth pc code)))))
     :in-theory (theory 'minimal-theory)))))

(local
 (defthmd s14-fetch-normalized-counter-values-determine-the-original-index
   (implies (and (s14-scratch-two-counter-envs-match a b)
                 (s14-scratch-index-uses-real-counters x))
     (equal (acl2::tp-index x a) (acl2::tp-index x b)))
   :hints (("Goal" :in-theory (e/d (s14-scratch-two-counter-envs-match
           s14-scratch-index-uses-real-counters s14-scratch-legal-counter acl2::tp-index)
           (acl2::tp-get nfix)) :do-not-induct t))))

(local
 (defthmd s14-fetch-normalized-counter-values-determine-the-original-index-list
   (implies (and (s14-scratch-two-counter-envs-match a b)
                 (s14-scratch-indices-use-real-counters xs))
     (equal (acl2::tp-indices xs a) (acl2::tp-indices xs b)))
   :hints (("Goal" :induct (len xs)
     :in-theory (enable s14-fetch-normalized-counter-values-determine-the-original-index
                         s14-scratch-indices-use-real-counters acl2::tp-indices)))))

(defthmd s14-fetch-literal-rom-address-is-the-original-counter-address
  (let* ((decoded (s14-fetch-literal-live-decode pc i j k ell pos))
         (index (s14-issued-rom-index i j k ell pos)))
    (implies (and (natp pc) (< pc 104) (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (member-equal arg (cddr (nth pc *s14-pc-insns*))) (eq (car arg) :rom))
      (equal (acl2::tp-address arg (cadr decoded)) (acl2::tp-address arg index))))
  :hints (("Goal"
    :use (s14-fetch-literal-decode-uses-the-issued-instruction-and-indices
          s14-fetch-certified-model-code-uses-the-five-literal-counters
          (:instance s14-fetch-template-member-uses-the-folded-counters (code *s14-pc-insns*)))
    :in-theory (union-theories '(s14-scratch-address-uses-real-counters acl2::tp-address
                 s14-fetch-normalized-counter-values-determine-the-original-index-list
                 (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-fetch-reference-read-is-present-in-the-decoded-arguments
   (implies (and (consp arg) (member-equal arg operands))
     (member-equal (list (acl2::tp-address arg index)
                         (acl2::tp-read (acl2::tp-address arg index) ram rom tape))
                   (acl2::tp-args operands index ram rom tape)))
   :hints (("Goal" :induct (len operands)
     :in-theory (e/d (acl2::tp-args member-equal) (acl2::tp-address acl2::tp-read))))))

(local
 (defthmd s14-fetch-memory-arguments-keep-every-nonimmediate-member
   (implies (and (member-equal a args) (not (eq (car a) :immediate)))
     (member-equal a (s14-fetch-m1-memory-arguments args)))
   :hints (("Goal" :induct (s14-fetch-m1-memory-arguments args)
     :in-theory (enable s14-fetch-m1-memory-arguments member-equal)))))

(defthmd s14-fetch-aligned-live-phase-uses-the-literal-cursor-transaction
  (let ((rom (acl2::stories260k-fixed-rom)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (acl2::m5d-engine-valid rom ref)
                  (equal (acl2::m5d-reference-cursor ref)
                    (acl2::m5d-logical-cursor (list 1 0 pc age i j k ell pos limit))))
      (and (equal (acl2::tp-get :age ref) age)
           (equal (s14-m1-effective-txn ref rom)
                  (acl2::tp-transaction (s14-fetch-literal-live-decode pc i j k ell pos)
                       (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))))
  :hints (("Goal"
    :use ((:instance acl2::m5ds-the-live-pipeline-transaction-is-the-original-decoded-cursor-operation
              (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
              (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
              (acl2::ref ref) (acl2::rom (acl2::stories260k-fixed-rom))))
    :in-theory (union-theories '(s14-fetch-literal-live-decode s14-m1-effective-txn
                 acl2::m5d-inflight acl2::m5d-cursor-transaction acl2::m5d-engine-valid
                 nfix zp natp)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-age-zero-immutable-argument-is-in-the-literal-m1-phase
  (let* ((rom (acl2::stories260k-fixed-rom))
         (ins (nth pc *s14-pc-insns*))
         (address (acl2::tp-address arg (s14-issued-rom-index i j k ell pos)))
         (word (acl2::tp-read address (acl2::tp-get :ram ref) rom (acl2::tp-get :tape ref))))
    (implies (and (natp pc) (< pc 104) (acl2::m5d-live-coordinate-p pc 0 i j k ell pos limit)
                  (acl2::m5d-engine-valid rom ref)
                  (equal (acl2::m5d-reference-cursor ref)
                    (acl2::m5d-logical-cursor (list 1 0 pc 0 i j k ell pos limit)))
                  (member-equal arg (cddr ins)) (eq (car arg) :rom)
                  (not (member-eq (car ins) '(:embed :lut))))
      (member-equal (list address word) (s14-fetch-m1-phase-arguments ref rom))))
  :hints (("Goal"
    :use ((:instance s14-fetch-aligned-live-phase-uses-the-literal-cursor-transaction (age 0))
          (:instance s14-fetch-literal-decode-uses-the-issued-instruction-and-indices (age 0))
          (:instance s14-fetch-literal-rom-address-is-the-original-counter-address (age 0))
          (:instance s14-fetch-reference-read-is-present-in-the-decoded-arguments
             (operands (cddr (nth pc *s14-pc-insns*)))
             (index (cadr (s14-fetch-literal-live-decode pc i j k ell pos)))
             (ram (acl2::tp-get :ram ref)) (rom (acl2::stories260k-fixed-rom)) (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-fetch-m1-phase-arguments acl2::tp-transaction
                 s14-fetch-memory-arguments-keep-every-nonimmediate-member acl2::tp-address
                 (:e zp) (:e nfix) (:e equal) (:e member-equal) car-cons cdr-cons)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
