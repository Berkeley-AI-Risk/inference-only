(in-package "SV")
(include-book "native-tape-counter-readback" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local
 (defthmd s14-numeric-counter-slices-match-the-reference-counts
   (let* ((cancel (or (equal rst 0) (equal permit 0)))
          (new-length (loghead 8 (if cancel 0 (if (equal writep 1) (1+ n) n))))
          (new-raw-cache (loghead 7 (if cancel 0 (if (equal done 1) n c)))))
     (implies (and (bitp rst) (bitp permit) (bitp writep) (bitp done)
                   (unsigned-byte-p 8 n) (<= n 129) (unsigned-byte-p 7 c)
                   (implies (and (not cancel) (equal writep 1) (equal done 0)) (< n 128))
                   (implies (and (not cancel) (equal done 1)) (and (equal writep 1) (<= n 128))))
       (and (equal new-length (if cancel 0 (if (equal writep 1) (1+ n) n)))
            (equal (s14-public-cache-view new-length new-raw-cache)
                   (if cancel 0 (if (equal done 1) n (s14-public-cache-view n c)))))))
   :hints (("Goal"
     :cases ((equal rst 0) (equal permit 0) (equal writep 0) (equal done 0)
             (equal n 128) (equal n 129))
     :in-theory (enable s14-public-cache-view bitp unsigned-byte-p integer-range-p
                 acl2::loghead-identity)
     :do-not-induct t))))

(local
 (defthmd s14-binary-tape-counter-select-is-a-logical-branch
   (implies (and (bitp bit) (integerp yes) (integerp no))
     (equal (4vec-? bit yes no) (if (equal bit 1) yes no)))
   :hints (("Goal" :in-theory (enable bitp 4vec-? 3vec-? 4vec-fix 4vec-p)
     :do-not-induct t))))

(local
 (defthmd s14-integer-counter-truncation-is-loghead
   (implies (and (member-equal width '(7 8)) (integerp value))
     (equal (4vec-concat width value 0) (loghead width value)))
   :hints (("Goal" :in-theory (enable 4vec-concat 4vec 4vec->upper 4vec->lower
                  2vec-p 2vec->val 4vec-zero-ext)
     :do-not-induct t))))

(local
 (defthmd s14-known-counter-adds-one
   (implies (integerp x) (equal (4vec-plus x 1) (1+ x)))
   :hints (("Goal" :in-theory (enable 4vec-plus 4vec-p 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val)
     :do-not-induct t))))

(local
 (defthmd s14-incremented-counter-stays-an-integer
   (implies (integerp n) (integerp (1+ n)))))

(local
 (defthmd s14-counter-slices-are-the-exact-length-and-logical-cache-update
   (let* ((cancel (or (equal rst 0) (equal permit 0)))
          (new-length (4vec-concat 8
                        (4vec-? rst (4vec-? permit (4vec-? writep (4vec-plus n 1) n) 0) 0) 0))
          (new-raw-cache (4vec-concat 7
                           (4vec-? rst (4vec-? permit (4vec-? done n c) 0) 0) 0)))
     (implies (and (bitp rst) (bitp permit) (bitp writep) (bitp done)
                   (unsigned-byte-p 8 n) (<= n 129) (unsigned-byte-p 7 c)
                   (implies (and (not cancel) (equal writep 1) (equal done 0)) (< n 128))
                   (implies (and (not cancel) (equal done 1)) (and (equal writep 1) (<= n 128))))
       (and (equal new-length (if cancel 0 (if (equal writep 1) (1+ n) n)))
            (equal (s14-public-cache-view new-length new-raw-cache)
                   (if cancel 0 (if (equal done 1) n (s14-public-cache-view n c)))))))
   :hints (("Goal"
      :use (s14-numeric-counter-slices-match-the-reference-counts)
      :in-theory (union-theories '(s14-binary-tape-counter-select-is-a-logical-branch
                 s14-integer-counter-truncation-is-loghead
                 s14-known-counter-adds-one bitp unsigned-byte-p integer-range-p
                 s14-incremented-counter-stays-an-integer (:e integerp) (:e equal)
                 (:e member-equal) (:e 4vec-concat) (:e loghead))
                (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-mode-valid-bounds-the-physical-length-register
   (implies (s14-native-legal-control-statep prior)
     (let ((n (s14-physical-owner-field :length prior)))
       (and (unsigned-byte-p 8 n) (<= n 129))))
   :hints (("Goal" :in-theory (union-theories '(s14-native-legal-control-statep s14-mode-valid
                   s14-fitted-public-mode car-cons cdr-cons)
                  (theory 'minimal-theory))
      :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-typed-tape-clock-increments-length-and-retains-the-logical-cache-count
  (let* ((pre (s14-public-native-pre prior rst rx))
         (next (s14-public-native-high prior rst rx))
         (permit (svex-env-lookup "chip/service/n216_7" pre))
         (writep (svex-env-lookup "chip/service/n135_3" pre))
         (done (svex-env-lookup "chip/service/done_Z" pre))
         (n (s14-physical-owner-field :length prior))
         (raw-cached (s14-physical-owner-field :cached prior))
         (cancel (or (equal rst 0) (equal permit 0))))
    (implies (and (bitp rst) (bitp rx) (bitp permit) (bitp writep) (bitp done)
                  (s14-native-legal-control-statep prior)
                  (unsigned-byte-p 7 raw-cached)
                  (implies (and (not cancel) (equal writep 1) (equal done 0)) (< n 128))
                  (implies (and (not cancel) (equal done 1)) (and (equal writep 1) (<= n 128))))
      (and (equal (caddr (s14-fitted-public-mode next))
                   (if cancel 0 (if (equal writep 1) (1+ n) n)))
           (equal (cadddr (s14-fitted-public-mode next))
                   (if cancel 0 (if (equal done 1) n (cadddr (s14-fitted-public-mode prior))))))))
  :hints (("Goal"
    :cases ((equal rst 0) (equal (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior rst rx)) 0)
            (equal (svex-env-lookup "chip/service/n135_3" (s14-public-native-pre prior rst rx)) 0)
            (equal (svex-env-lookup "chip/service/done_Z" (s14-public-native-pre prior rst rx)) 0))
    :use (s14-real-tape-counters-advance-from-the-actual-sampled-controls
          s14-mode-valid-bounds-the-physical-length-register
          (:instance s14-counter-slices-are-the-exact-length-and-logical-cache-update
             (n (s14-physical-owner-field :length prior))
             (c (s14-physical-owner-field :cached prior))
             (permit (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior rst rx)))
             (writep (svex-env-lookup "chip/service/n135_3" (s14-public-native-pre prior rst rx)))
             (done (svex-env-lookup "chip/service/done_Z" (s14-public-native-pre prior rst rx)))))
    :in-theory (union-theories '(s14-fitted-public-mode bitp (:e 4vec-concat) (:e <)
              (:e equal) (:e binary-+) car-cons cdr-cons)
            (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
