; Identify the actual running edge that first needs the embedding token.
(in-package "SV")

(include-book "native-joint-v2-token-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-aligned-running-contacts" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-token-embedding-read-cursor-p (view)
  (and (equal (car view) 1) (equal (nth 2 view) 1) (equal (nth 3 view) 1)))

(local
 (defthm s14-embedding-read-target-comes-from-the-token-prefetch
   (implies (and (natp age)
                 (s14-token-embedding-read-cursor-p (acl2::m5d-pc-target pc age i j k ell pos limit)))
     (and (equal pc 1) (equal age 0)))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(s14-token-embedding-read-cursor-p acl2::m5d-pc-target
           natp nth (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-token-uncancelled-is-the-literal-running-permit
   (equal (m5d-vg-uncancelled prior rx)
          (equal (svex-env-lookup "chip/service/n216_7" (s14-public-native-pre prior 1 rx)) 1))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-uncancelled s14-public-native-pre s14-native-observed-rise
           s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-the-actual-running-cursor-identifies-the-token-prefetch-edge
  (b* ((view (m5d-vg-cursor-view prior))
       (after (m5d-vg-cursor-view (s14-public-native-high prior 1 rx))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run) (bitp rx)
                  (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-known-words (s14-public-native-base 1 rx prior)))
      (and (implies (acl2::m5d-token-latch-needed-by-cursor-p after)
               (or (acl2::m5d-token-latch-needed-by-cursor-p view)
                   (s14-token-prefetch-cursor-p view)))
           (implies (s14-token-embedding-read-cursor-p after)
             (s14-token-prefetch-cursor-p view)))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original (pins (list 1 rx)))
          (:instance s14-aligned-original-running-clock-has-released-physical-permit (pins (list 1 rx)))
          (:instance s14-running-token-consumption-cannot-start-before-the-prefetch-cursor
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-embedding-read-target-comes-from-the-token-prefetch
             (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
             (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
             (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
             (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          m5d-active-state-p m5d-canonical-running acl2::m5d-live-coordinate-p
          acl2::m5d-hardware-coordinate-p s14-token-prefetch-cursor-p
          s14-token-uncancelled-is-the-literal-running-permit (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-an-embedding-rom-read-requires-the-retained-token
  (implies (s14-token-embedding-read-cursor-p view)
    (acl2::m5d-token-latch-needed-by-cursor-p view))
  :hints (("Goal"
    :in-theory (union-theories '(s14-token-embedding-read-cursor-p acl2::m5d-token-latch-needed-by-cursor-p
          (:e posp) (:e equal)) (theory 'minimal-theory)))))
