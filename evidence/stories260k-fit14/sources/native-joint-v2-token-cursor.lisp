; Token consumers come after the first prefetch within each position.
(in-package "SV")

(include-book "native-v2-token-cursor-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-cursor-observed" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-command-owner" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-command-step-edge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-public-busy" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-token-prefetch-cursor-p (view)
  (and (equal (nth 2 view) 1) (equal (nth 3 view) 0)))

(defthmd s14-running-token-consumption-cannot-start-before-the-prefetch-cursor
  (b* ((view (list 1 0 pc age i j k ell pos limit))
       (next (s14-public-native-high prior 1 rx)))
    (implies (and (equal (m5d-vg-cursor-view prior) view)
                  (natp pc) (natp age) (s14-progress-domain view)
                  (bitp rx) (m5d-vg-known-words (s14-public-native-base 1 rx prior))
                  (m5d-vg-uncancelled prior rx) (m5d-vg-healthy-contacts prior rx)
                  (acl2::m5d-token-latch-needed-by-cursor-p (m5d-vg-cursor-view next)))
      (or (acl2::m5d-token-latch-needed-by-cursor-p view) (s14-token-prefetch-cursor-p view))))
  :hints (("Goal"
    :cases ((equal pc 0) (equal pc 1))
    :use (m5d-routed-cursor-advances-m1-from-the-actual-prior-registers
          (:instance acl2::m5d-pc-zero-advances-before-the-first-use-of-the-retained-token
             (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell)
             (acl2::pos pos) (acl2::limit limit)))
    :in-theory (union-theories '(acl2::m5d-token-latch-needed-by-cursor-p s14-token-prefetch-cursor-p
          nth posp natp (:e nth) (:e binary-+) (:e <) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-aligned-token-busy-is-the-original-live-plan
   (implies (s14-joint-public-and-storage-alignment rom prior phase ref)
     (equal (car (m5d-vg-cursor-view prior)) (if (acl2::tp-get :plan ref) 1 0)))
   :hints (("Goal"
     :use s14-public-busy-and-the-fitted-cursor-use-the-same-old-delay-register
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-fitted-old-busy-and-length-match
           (:e equal)) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-parked-clock-leaves-no-immediate-token-latch-use
  (b* ((rst (car pins)) (rx (cadr pins))
       (next (s14-public-native-high prior rst rx))
       (next-phase (s14-routed-uart-phase-next prior phase rst rx))
       (next-ref (acl2::m5ds-next pins edge rom ref)))
    (implies (and (bitp rst) (bitp rx)
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (s14-joint-public-and-storage-alignment rom next next-phase next-ref)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (not (equal (acl2::m5ds-phase pins ref) :run)))
      (not (acl2::m5d-token-latch-needed-by-cursor-p (m5d-vg-cursor-view next)))))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins ref) :launch))
    :use (m5ds-m1-step-loads-all-ten-actual-cursor-fields-without-any-arithmetic-status-precondition
          s14-old-uart-and-physical-busy-and-length-determine-the-service-owner
          m5ds-five-raw-register-views-are-the-five-original-public-service-fields
          (:instance s14-aligned-token-busy-is-the-original-live-plan
             (prior (s14-public-native-high prior (car pins) (cadr pins)))
             (phase (s14-routed-uart-phase-next prior phase (car pins) (cadr pins)))
             (ref (acl2::m5ds-next pins edge rom ref)))
          (:instance acl2::m5ds-original-parked-cycle-retains-or-invalidates-its-architectural-state
             (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s ref))
          (:instance acl2::m5ds-reference-transmission-excludes-a-live-plan (acl2::s ref)))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          acl2::m5d-token-latch-needed-by-cursor-p acl2::m5ds-phase member-equal bitp
          nth (:e nth) (:e binary-+) (:e <) (:e zp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
