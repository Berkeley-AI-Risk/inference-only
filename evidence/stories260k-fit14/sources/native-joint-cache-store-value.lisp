; The actual fitted key and value RAM feed comes from the same native result bus
; used by the 104 writeback proofs.
(in-package "SV")

(include-book "routed-kv-cold-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-write-result" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s14-actual-cache-store-data-is-the-low-native-result-bus
  (equal (m5d-rkv-store-data width prior rx)
         (s14-native-store-result-projection width
            (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
  :hints (("Goal"
    :induct (m5d-rkv-store-data width prior rx)
    :in-theory (union-theories '(m5d-rkv-store-data s14-native-store-result-projection
                m5d-kv-original-result-bit m5d-kv-board-low mv-nth
                (:e mv-nth) (:e zp) (:e binary-+) (:e 4vec-concat) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(local
 (defthmd s14-cache-low-result-concat-is-loghead-for-an-integer
   (implies (and (natp width) (integerp value))
     (equal (4vec-concat width value 0) (loghead width value)))
   :hints (("Goal"
     :in-theory (e/d (4vec-concat 4vec 4vec->upper 4vec->lower
                       2vec-p 2vec->val bitops::logapp-of-j-0)
                    (loghead))))))

(defthmd s14-original-native-result-on-cache-writeback-supplies-the-required-cache-store-value
  (let* ((snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))
         (tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape)))
    (implies (implies (m5d-rkv-store-event pc age)
                     (equal (s14-native-store-result-projection 64 snapshot)
                            (loghead 64 (nth 3 tx))))
      (m5d-rkv-store-value-aligned pc age i j k ell pos ram rom tape prior rx)))
  :hints (("Goal"
    :use ((:instance s14-actual-cache-store-data-is-the-low-native-result-bus (width 16))
          (:instance s14-slicing-the-selected-native-result-preserves-the-low-bits-of-every-real-width
            (w 16) (n 64) (snapshot (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil)))))
    :in-theory (union-theories '(m5d-rkv-store-value-aligned
          s14-cache-low-result-concat-is-loghead-for-an-integer
          bitops::loghead-of-loghead-1 (:t loghead) (:e nfix) (:e natp) (:e <) (:e integerp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
