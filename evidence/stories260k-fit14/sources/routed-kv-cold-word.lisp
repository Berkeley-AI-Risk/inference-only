(in-package "SV")
(include-book "routed-kv-read-cycles" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))
(defun m5d-rkv-bit-at (addr plane)
 (4vec-concat 1 (4vec-part-select addr 1 (4vec-concat 16384 plane (4vec-x))) 0))
(local (defthm m5d-rkv-upper-and-lower-of-an-integer
 (implies (integerp x) (and (equal (4vec->upper x) x) (equal (4vec->lower x) x)))
 :hints (("Goal" :in-theory (enable 4vec->upper 4vec->lower)))))
(local (defthmd m5d-rkv-look-through-plane-truncation
 (implies (unsigned-byte-p 14 addr)
  (equal (m5d-rkv-bit-at addr plane)
         (4vec (logbit addr (4vec->upper plane)) (logbit addr (4vec->lower plane)))))
 :hints (("Goal" :in-theory (enable m5d-rkv-bit-at 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                                    4vec-concat 2vec-p 2vec->val logbit bitops::logbitp-of-loghead-split)
                :do-not-induct t))))
(local (defthm m5d-rkv-low-bit (equal (loghead 1 x) (acl2::bool->bit (logbitp 0 x)))
 :hints (("Goal" :use ((:instance bitops::loghead-1-of-logtail (n 0))) :in-theory (enable logbit)))))
(local (defthmd m5d-rkv-one-physical-bit-after-writing-or-framing
 (implies (and (unsigned-byte-p 14 addr) (unsigned-byte-p 14 write))
  (equal (m5d-rkv-bit-at addr (4vec-concat 16384 (if enabled (4vec-part-install write 1 old di) old) 0))
   (if (and enabled (equal addr write)) (4vec-concat 1 di 0) (m5d-rkv-bit-at addr old))))
 :hints (("Goal" :in-theory (e/d (m5d-rkv-look-through-plane-truncation 4vec-concat 4vec-part-install
                                    4vec-rsh 4vec-shift-core 4vec-zero-ext 2vec-p 2vec->val logbit
        bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)
                                  (m5d-rkv-bit-at (acl2::tau-system)))
                :do-not-induct t))))

(defun m5d-rkv-store-data (n prior rx)
 (if (zp n) 0 (4vec-concat (1- n) (m5d-rkv-store-data (1- n) prior rx)
                        (4vec-concat 1 (m5d-kv-original-result-bit (1- n) prior rx) 0))))
(local (defthmd m5d-rkv-store-row-is-14-bits
 (unsigned-byte-p 14 (m5d-kv-row ell pos i))
 :hints (("Goal" :in-theory (enable m5d-kv-row bitops::unsigned-byte-p-of-logapp)))))
(defthmd m5d-routed-cold-cell-write-and-frame
 (let ((s (list 1 0 pc age i j k ell pos limit)) (selected (m5d-kv-write-selected v bank pc age ell)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16) (unsigned-byte-p 14 row)
    (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
    (m5d-kv-port-typing v bank prior rx))
   (equal (m5d-rkv-ram-bit v bank plane row (s14-public-native-high prior 1 rx))
       (if (and selected (equal row (m5d-kv-row ell pos i)))
          (4vec-concat 1 (m5d-kv-original-result-bit plane prior rx) 0)
        (m5d-rkv-ram-bit v bank plane row prior)))))
 :hints (("Goal" :use (m5d-routed-kv-whole-plane-write-and-frame
    (:instance m5d-rkv-one-physical-bit-after-writing-or-framing (addr row) (write (m5d-kv-row ell pos i))
         (enabled (m5d-kv-write-selected v bank pc age ell)) (old (m5d-kv-raw-register v bank plane prior))
         (di (m5d-kv-original-result-bit plane prior rx))))
  :in-theory (union-theories '(m5d-rkv-store-row-is-14-bits m5d-rkv-ram-bit m5d-rkv-bit-at) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-rkv-lift-cold-cell-update
 (let ((s (list 1 0 pc age i j k ell pos limit)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp n) (<= n 16) (unsigned-byte-p 14 row)
    (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
    (m5d-kv-port-typing v bank prior rx))
   (equal (m5d-rkv-ram-word v bank n row (s14-public-native-high prior 1 rx))
       (if (and (m5d-kv-write-selected v bank pc age ell) (equal row (m5d-kv-row ell pos i)))
          (m5d-rkv-store-data n prior rx)
         (m5d-rkv-ram-word v bank n row prior)))))
 :hints (("Goal" :induct (m5d-rkv-ram-word v bank n row prior)
      :in-theory (e/d (m5d-rkv-ram-word m5d-rkv-store-data)
        (4vec-concat m5d-rkv-ram-bit m5d-kv-original-result-bit s14-public-native-high m5d-vg-cursor-view
         s14-progress-domain m5d-vg-uncancelled m5d-kv-port-typing m5d-kv-write-selected m5d-kv-row)))
      ("Subgoal *1/2" :use ((:instance m5d-routed-cold-cell-write-and-frame (plane (1- n))))))))
(defun m5d-rkv-logical-word (v layer pos lane prior)
 (m5d-rkv-ram-word v (m5d-rkv-bank layer) 16 (m5d-kv-row layer pos lane) prior))
(defun m5d-rkv-index-p (e p lane) (and (unsigned-byte-p 3 e) (< e 5) (unsigned-byte-p 7 p) (unsigned-byte-p 5 lane)))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))
(local (fgl::def-fgl-thm m5d-rkv-geometry-separates-every-valid-cache-word
 (implies (and (m5d-rkv-index-p e p x) (m5d-rkv-index-p ell pos i))
   (equal (and (equal (m5d-rkv-bank e) (m5d-rkv-bank ell)) (equal (m5d-kv-row e p x) (m5d-kv-row ell pos i)))
          (and (equal e ell) (equal p pos) (equal x i)))) :rule-classes nil))
(defun m5d-rkv-store-clock (v pc age) (and (equal pc (if v 39 38)) (equal age 7)))
(local (fgl::def-fgl-thm m5d-rkv-lane-count-of-fitted-stores
 (implies (unsigned-byte-p 7 pos)
  (and (equal (nth 3 (s14-progress-decode 38 pos)) 32) (equal (nth 3 (s14-progress-decode 39 pos)) 32))) :rule-classes nil))
(local (defthmd m5d-rkv-legal-store-index
 (implies (and (m5d-rkv-store-clock v pc age) (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
   (m5d-rkv-index-p ell pos i))
 :hints (("Goal" :use (m5d-rkv-lane-count-of-fitted-stores)
    :in-theory (e/d (m5d-rkv-index-p m5d-rkv-store-clock s14-progress-domain unsigned-byte-p) (s14-progress-decode))
    :do-not-induct t))))
(defthmd m5d-routed-cold-word-changes-only-for-the-unique-scheduled-model-address
 (let* ((s (list 1 0 pc age i j k ell pos limit)) (bank (m5d-rkv-bank e)))
  (implies (and (bitp rx) (booleanp v) (m5d-rkv-index-p e p x)
    (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
    (m5d-kv-port-typing v bank prior rx))
   (equal (m5d-rkv-logical-word v e p x (s14-public-native-high prior 1 rx))
        (if (and (m5d-rkv-store-clock v pc age) (equal e ell) (equal p pos) (equal x i))
             (m5d-rkv-store-data 16 prior rx)
           (m5d-rkv-logical-word v e p x prior)))))
 :hints (("Goal" :use (m5d-rkv-legal-store-index m5d-rkv-geometry-separates-every-valid-cache-word
     (:instance m5d-rkv-lift-cold-cell-update (n 16) (bank (m5d-rkv-bank e)) (row (m5d-kv-row e p x))))
   :in-theory (union-theories '(m5d-rkv-logical-word m5d-rkv-store-row-is-14-bits m5d-rkv-bank bitp m5d-kv-write-selected
        m5d-rkv-store-clock (:e equal) (:e natp) (:e <)) (theory 'minimal-theory)) :do-not-induct t)))

