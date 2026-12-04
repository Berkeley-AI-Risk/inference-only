(in-package "SV")
(include-book "native-exp-response-word" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (in-theory (disable s14-machine-tables (:e s14-machine-tables)
                     s14-fitted-exp-memory-input-term (:e s14-fitted-exp-memory-input-term)
                     s14-exp-native-lane-transfer-enabled s14-exp-native-sampled-address
                     s14-exp-native-cut-lane-eval s14-exp-read-cut-word
                     s14-exp-native-lane-registered-word s14-public-native-high (tau-system))))

(local
 (defthmd s14-four-bit-concatenation-has-the-exact-upper-and-lower-parts
   (and (equal (4vec->upper (4vec-concat 4 x rest))
               (logapp 4 (4vec->upper x) (4vec->upper rest)))
        (equal (4vec->lower (4vec-concat 4 x rest))
               (logapp 4 (4vec->lower x) (4vec->lower rest))))
   :hints (("Goal" :in-theory (e/d (4vec-concat 2vec-p 2vec->val 2vec)
                                        (logapp 4vec->upper 4vec->lower))))))

(local
 (defthmd s14-packing-after-slicing-the-same-four-bits-is-identical
   (equal (4vec-concat 4 (4vec-concat 4 x 0) rest) (4vec-concat 4 x rest))
   :hints (("Goal"
     :use ((:instance 4vec-equal
                 (upper (4vec->upper (4vec-concat 4 (4vec-concat 4 x 0) rest)))
                 (lower (4vec->lower (4vec-concat 4 (4vec-concat 4 x 0) rest)))
                 (x (4vec-concat 4 x rest))))
     :in-theory (e/d (s14-four-bit-concatenation-has-the-exact-upper-and-lower-parts
                      bitops::logapp-of-loghead bitops::logapp-of-j-0)
                     (4vec-concat logapp 4vec-equal 4vec->upper 4vec->lower))
     :do-not-induct t))))

(local
 (defun s14-exp-packed-truncated-cut-suffix (lane count forms env)
   (declare (xargs :measure (nfix count)))
   (if (zp count) 0
       (4vec-concat 4 (svex-eval (nth lane forms) env)
                       (s14-exp-packed-truncated-cut-suffix (1+ lane) (1- count) forms env)))))

(local
 (defthmd s14-exp-suffix-decomposes-at-the-listed-lane
  (implies (and (natp lane) (< lane (len forms)))
    (equal (nthcdr lane forms) (cons (nth lane forms) (nthcdr (1+ lane) forms))))
  :hints (("Goal" :induct (nthcdr lane forms) :in-theory (enable nth nthcdr)))))

(local
 (defthmd s14-packing-the-tail-of-the-same-cut-list-is-syntax-independent
   (implies (and (natp lane) (natp n) (equal (+ lane n) (len forms)))
     (equal (s14-exp-packed-truncated-cut-suffix lane n forms env)
            (s14-assemble-fitted-exp-word (svexlist-eval (nthcdr lane forms) env))))
   :hints (("Goal" :induct (s14-exp-packed-truncated-cut-suffix lane n forms env)
     :in-theory (e/d (s14-exp-packed-truncated-cut-suffix s14-assemble-fitted-exp-word
                        svexlist-eval)
                    (nth nthcdr)))
           ("Subgoal *1/2" :use (s14-exp-suffix-decomposes-at-the-listed-lane)))))

(local
 (defthmd s14-live-sampled-rom-ports-capture-the-correct-four-bit-values-through-the-suffix
  (let* ((rise (s14-exp-native-rise-expression-env prior rst rx))
         (high (s14-public-native-high prior rst rx))
         (addr (s14-exp-native-sampled-address prior rst rx))
         (env (s14-exp-board-lookup-environment addr)))
    (implies (and (natp lane) (natp n) (<= (+ lane n) 8)
                  (s14-exp-native-all-lanes-sample lane n rise))
      (equal (s14-assemble-fitted-exp-word (s14-exp-native-observed-lane-values lane n high))
             (s14-exp-packed-truncated-cut-suffix lane n *s14-fitted-exp-lookup-forms* env))))
  :hints (("Goal" :induct (s14-exp-native-observed-lane-values lane n (s14-public-native-high prior rst rx))
     :in-theory (e/d (s14-exp-packed-truncated-cut-suffix s14-assemble-fitted-exp-word
                        s14-exp-native-all-lanes-sample s14-exp-native-observed-lane-values)
                      (4vec-concat s14-exp-board-lookup-environment
                       s14-exp-native-rise-expression-env)))
          ("Subgoal *1/2"
           :use (s14-exp-physical-capture-uses-the-actual-sampled-address
                 s14-physical-exponential-cut-selects-the-same-immutable-rom-lane)
           :in-theory (e/d (s14-packing-after-slicing-the-same-four-bits-is-identical)
                        (4vec-concat s14-exp-board-lookup-environment
                         s14-exp-native-rise-expression-env))))))

(defthmd s14-real-31-bit-exponential-response-equals-the-authentic-table-word
  (let* ((rise (s14-exp-native-rise-expression-env prior rst rx))
         (high (s14-public-native-high prior rst rx))
         (addr (s14-exp-native-sampled-address prior rst rx))
         (value (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31)) high)))
    (implies (and (s14-exp-native-all-lanes-sample 0 8 rise) (unsigned-byte-p 12 addr))
      (and (equal value (nth addr (exp-words))) (posp value) (<= value 1073741824))))
  :hints (("Goal"
    :use ((:instance s14-real-exp-word-is-the-31-bit-pack-of-the-eight-native-registers
                      (high (s14-public-native-high prior rst rx)))
          (:instance s14-every-fitted-exp-lookup-word-is-the-original-positive-table-value
                      (addr (s14-exp-native-sampled-address prior rst rx)))
          (:instance s14-live-sampled-rom-ports-capture-the-correct-four-bit-values-through-the-suffix
                     (lane 0) (n 8))
          (:instance s14-packing-the-tail-of-the-same-cut-list-is-syntax-independent
                     (lane 0) (n 8) (forms *s14-fitted-exp-lookup-forms*)
                     (env (s14-exp-board-lookup-environment (s14-exp-native-sampled-address prior rst rx)))))
    :in-theory (union-theories '(s14-exp-read-cut-word (:e len) (:e natp) (:e <) (:e nthcdr)
                (:e binary-+) (:e equal) (:e car) (:e cdr) (:e consp))
              (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
