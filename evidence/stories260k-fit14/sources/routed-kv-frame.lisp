(in-package "SV")
(include-book "routed-kv-addresses" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(local (defthmd m5d-kv-chosen-branch
 (implies (and (4vec-p a) (4vec-p b)) (and (equal (4vec-?* 1 a b) a) (equal (4vec-?* 0 a b) b)))
 :hints (("Goal" :in-theory (enable 4vec-?* 3vec-?* 3vec-fix)))))
(defund m5d-kv-original-result-bit (plane prior rx)
 (svex-env-lookup (m5d-kv-contact-bit "result" plane) (m5d-kv-board-low prior rx)))
(defthmd m5d-routed-kv-whole-plane-write-and-frame
 (b* ((s (list 1 0 pc age i j k ell pos limit))
      (selected (m5d-kv-write-selected v bank pc age ell))
      (before (m5d-kv-raw-register v bank plane prior))
      (data (m5d-kv-original-result-bit plane prior rx)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16)
    (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
    (m5d-kv-port-typing v bank prior rx))
   (equal (m5d-kv-raw-register v bank plane (s14-public-native-high prior 1 rx))
      (4vec-concat 16384 (if selected (4vec-part-install (m5d-kv-row ell pos i) 1 before data) before) 0))))
 :hints (("Goal" :cases ((m5d-kv-write-selected v bank pc age ell))
   :use (m5d-every-routed-kv-plane-is-its-physical-write-port-transition
        m5d-physical-kv-port-authorizes-only-its-scheduled-store m5d-physical-kv-write-selects-the-scheduled-row
        m5d-kv-data-is-the-original-pre-edge-result-bit
        (:instance m5d-kv-chosen-branch (a (4vec-part-install (m5d-kv-fitted-address v prior rx) 1
                (m5d-kv-raw-register v bank plane prior) (m5d-kv-probe-bit (m5d-kv-contact-bit "result" plane) prior rx)))
                 (b (m5d-kv-raw-register v bank plane prior))))
   :in-theory (union-theories '(m5d-kv-original-result-bit m5d-kv-raw-register 4vec-p-of-svex-env-lookup
       4vec-p-of-4vec-part-install) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5d-kv-row-width
 (unsigned-byte-p 14 (m5d-kv-row ell pos i))
 :hints (("Goal" :in-theory (enable m5d-kv-row bitops::unsigned-byte-p-of-logapp)))))
(defun m5d-kv-integer-overwrite (wa di before)
 (loghead 16384 (logapp wa before (logapp 1 di (logtail (+ 1 (nfix wa)) before)))))
(local (defthmd m5d-kv-word-concat-integer
 (implies (and (natp w) (integerp a) (integerp b)) (equal (4vec-concat w a b) (logapp w a b)))
 :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 2vec-p 2vec->val)))))
(local (defthmd m5d-kv-one-native-part-write
 (implies (and (natp wa) (integerp before) (integerp data))
  (equal (4vec-part-install wa 1 before data)
         (logapp wa before (logapp 1 data (logtail (+ 1 (nfix wa)) before)))))
 :hints (("Goal" :in-theory (e/d (4vec-part-install 4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower
             4vec 2vec-p 2vec->val 2vec m5d-kv-word-concat-integer) ((acl2::tau-system) logapp logtail))))))
(local (defthmd m5d-kv-native-integer-overwrite
 (implies (and (natp wa) (integerp before) (integerp data))
  (equal (4vec-concat 16384 (4vec-part-install wa 1 before data) 0) (m5d-kv-integer-overwrite wa data before)))
 :hints (("Goal" :in-theory (union-theories '(m5d-kv-integer-overwrite m5d-kv-word-concat-integer
     m5d-kv-one-native-part-write (:e natp) (:t logapp) (:e integerp) bitops::logapp-of-j-0)
     (theory 'minimal-theory)) :do-not-induct t))))
(local (defthmd m5d-kv-overwrite-at-probe
 (implies (and (unsigned-byte-p 14 probe) (unsigned-byte-p 14 wa) (integerp before) (bitp data))
  (equal (logbit probe (m5d-kv-integer-overwrite wa data before)) (if (equal probe wa) data (logbit probe before))))
 :hints (("Goal" :cases ((< probe wa) (equal probe wa) (equal data 0))
   :in-theory (enable m5d-kv-integer-overwrite logbit bitp bitops::logbitp-of-logapp-split bitops::logbitp-of-loghead-split)))))
(local (defthmd m5d-kv-installed-bit-and-frame
 (implies (and (unsigned-byte-p 14 probe) (unsigned-byte-p 14 wa) (integerp before) (bitp data))
  (equal (logbit probe (4vec-concat 16384 (4vec-part-install wa 1 before data) 0))
         (if (equal probe wa) data (logbit probe before))))
 :hints (("Goal" :use (m5d-kv-native-integer-overwrite m5d-kv-overwrite-at-probe)
     :in-theory (enable bitp unsigned-byte-p) :do-not-induct t))))
(local (defthmd m5d-kv-held-bit
 (implies (and (unsigned-byte-p 14 probe) (integerp before))
  (equal (logbit probe (4vec-concat 16384 before 0)) (logbit probe before)))
 :hints (("Goal" :in-theory (e/d (m5d-kv-word-concat-integer logbit bitops::logbitp-of-loghead-split)
                                    ((acl2::tau-system) 4vec-concat))))))
(defthmd m5d-every-routed-kv-bit-is-written-only-at-its-own-m1-coordinate
 (b* ((s (list 1 0 pc age i j k ell pos limit))
      (selected (m5d-kv-write-selected v bank pc age ell)) (row (m5d-kv-row ell pos i))
      (before (m5d-kv-raw-register v bank plane prior)) (di (m5d-kv-original-result-bit plane prior rx)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16) (unsigned-byte-p 14 probe)
      (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
      (m5d-kv-port-typing v bank prior rx) (integerp before) (implies selected (bitp di)))
    (equal (logbit probe (m5d-kv-raw-register v bank plane (s14-public-native-high prior 1 rx)))
           (if (and selected (equal probe row)) di (logbit probe before)))))
 :hints (("Goal" :cases ((m5d-kv-write-selected v bank pc age ell)) :use (m5d-routed-kv-whole-plane-write-and-frame)
       :in-theory (union-theories '(m5d-kv-row-width m5d-kv-installed-bit-and-frame m5d-kv-held-bit) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd m5d-routed-cursor-and-kv-memory-take-the-same-m1-clock
 (b* ((s (list 1 0 pc age i j k ell pos limit)) (high (s14-public-native-high prior 1 rx))
      (selected (m5d-kv-write-selected v bank pc age ell)) (row (m5d-kv-row ell pos i))
      (before (m5d-kv-raw-register v bank plane prior)) (di (m5d-kv-original-result-bit plane prior rx))
      (next (m5d-vg-cursor-view high)) (after (acl2::m5d-logical-cursor next)))
  (implies (and (bitp rx) (booleanp v) (bitp bank) (natp plane) (< plane 16) (unsigned-byte-p 14 probe)
      (equal (m5d-vg-cursor-view prior) s) (s14-progress-domain s) (m5d-vg-uncancelled prior rx)
      (m5d-kv-port-typing v bank prior rx) (integerp before) (implies selected (bitp di))
      (m5d-vg-known-words (s14-public-native-base 1 rx prior)) (m5d-vg-healthy-contacts prior rx))
     (and (equal next (acl2::m5d-pc-target pc age i j k ell pos limit))
          (equal after (acl2::m5d-next-program-cursor (acl2::m5d-logical-cursor s)))
          (equal (acl2::m5d-clock-budget after) (1- (acl2::m5d-clock-budget (acl2::m5d-logical-cursor s))))
          (equal (logbit probe (m5d-kv-raw-register v bank plane high))
                 (if (and selected (equal probe row)) di (logbit probe before))))))
 :hints (("Goal" :use (m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
                        m5d-every-routed-kv-bit-is-written-only-at-its-own-m1-coordinate)
            :in-theory (theory 'minimal-theory) :do-not-induct t)))

