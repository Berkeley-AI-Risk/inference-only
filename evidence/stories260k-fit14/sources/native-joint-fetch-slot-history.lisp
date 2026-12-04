; Keep the actual original and observer endpoints of the two FETCH clocks.
(in-package "SV")

(include-book "native-joint-slot-source-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s14-released-fetch-step-ghost (prior rx edge ghost)
  (mv-let (record next-ghost)
    (s14-physical-record (s14-public-native-pre prior 1 rx)
                        (s14-public-native-post prior 1 rx) edge ghost)
    (declare (ignore record))
    next-ghost))

(defund s14-actual-two-fetch-path-p (witness prior ghost edge rom ref)
  (b* (((list start start-ref start-ghost first-edge r0 r1) witness)
       (first (list 1 r0))
       (middle (s14-public-native-high start 1 r0))
       (mid-ref (acl2::m5ds-next first first-edge rom start-ref))
       (mid-ghost (s14-released-fetch-step-ghost start r0 first-edge start-ghost))
       (age (acl2::tp-get :age ref)))
    (implies (acl2::tp-get :plan ref)
      (case age
        (1 (and (true-listp witness) (equal (len witness) 6) (natp first-edge)
                (equal (nfix (acl2::tp-get :age start-ref)) 0)
                (equal (acl2::m5ds-phase first start-ref) :run)
                (equal prior middle) (equal ref mid-ref) (equal ghost mid-ghost)
                (equal edge (+ 1 first-edge))))
        (2 (and (true-listp witness) (equal (len witness) 6) (natp first-edge)
                (equal (nfix (acl2::tp-get :age start-ref)) 0)
                (equal (acl2::m5ds-phase first start-ref) :run)
                (equal (acl2::tp-get :age mid-ref) 1)
                (equal (acl2::m5ds-phase (list 1 r1) mid-ref) :run)
                (equal prior (s14-public-native-high middle 1 r1))
                (equal ref (acl2::m5ds-next (list 1 r1) (+ 1 first-edge) rom mid-ref))
                (equal ghost (s14-released-fetch-step-ghost middle r1 (+ 1 first-edge) mid-ghost))
                (equal edge (+ 2 first-edge))))
        (otherwise t)))))

(defund s14-actual-two-fetch-path-next (pins prior ghost edge ref witness)
  (and (equal (acl2::m5ds-phase pins ref) :run)
       (case (nfix (acl2::tp-get :age ref))
         (0 (list prior ref ghost edge (cadr pins) nil))
         (1 (list (nth 0 witness) (nth 1 witness) (nth 2 witness)
                  (nth 3 witness) (nth 4 witness) (cadr pins)))
         (otherwise nil))))

(defthmd s14-actual-service-clock-carries-the-two-fetch-reference-and-observer-endpoints
  (b* ((next (s14-public-native-high prior (car pins) (cadr pins)))
       (next-ref (acl2::m5ds-next pins edge rom ref))
       ((mv & next-ghost) (s14-physical-record
           (s14-public-native-pre prior (car pins) (cadr pins))
           (s14-public-native-post prior (car pins) (cadr pins)) edge ghost)))
    (implies (and (natp edge) (equal pins (list (car pins) (cadr pins)))
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-actual-two-fetch-path-p witness prior ghost edge rom ref))
      (s14-actual-two-fetch-path-p (s14-actual-two-fetch-path-next pins prior ghost edge ref witness)
                                  next next-ghost (1+ edge) rom next-ref)))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age ref)) 0) (equal (acl2::tp-get :age ref) 1))
    :use (s14-positive-age-original-service-successor-retains-its-slot-fields
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s ref)))
    :in-theory (union-theories '(s14-actual-two-fetch-path-p s14-actual-two-fetch-path-next
          s14-released-fetch-step-ghost mv-nth (:e mv-nth) nfix natp posp nth len true-listp
          (:e zp) (:e nfix) (:e natp) (:e posp) (:e <) (:e binary-+)
          (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defun s14-track-two-fetch-endpoints (history prior ghost edge rom ref witness)
  (if (endp history)
      (list prior ghost edge ref witness)
    (b* ((pins (car history))
         ((mv next pre post) (s14-native-observed-rise prior pins))
         ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
      (s14-track-two-fetch-endpoints (cdr history) next next-ghost (1+ edge) rom
        (acl2::m5ds-next pins edge rom ref)
        (s14-actual-two-fetch-path-next pins prior ghost edge ref witness)))))

(local
 (defthmd s14-legal-pin-prefix-head-is-the-exact-sampled-pair
   (implies (and (acl2::tp-pins-p history) (consp history))
     (equal (car history) (list (caar history) (cadar history))))
   :hints (("Goal"
     :expand ((acl2::tp-pins-p history) (len (car history)) (len (cdar history))
              (len (cddar history)))
     :in-theory (enable true-listp)
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-literal-pin-prefix-keeps-its-actual-two-fetch-history
  (b* (((list end end-ghost end-edge end-ref end-witness)
        (s14-track-two-fetch-endpoints history prior ghost edge rom ref witness)))
    (implies (and (acl2::tp-pins-p history) (natp edge)
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-actual-two-fetch-path-p witness prior ghost edge rom ref))
      (s14-actual-two-fetch-path-p end-witness end end-ghost end-edge rom end-ref)))
  :hints (("Goal"
    :induct (s14-track-two-fetch-endpoints history prior ghost edge rom ref witness)
    :in-theory (union-theories '(s14-track-two-fetch-endpoints acl2::tp-pins-p
          endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))
   ("Subgoal *1/2"
    :use (s14-legal-pin-prefix-head-is-the-exact-sampled-pair
          (:instance s14-actual-service-clock-carries-the-two-fetch-reference-and-observer-endpoints
             (pins (car history)))
          (:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
             (acl2::pins (car history)) (acl2::edge edge) (acl2::s ref) (acl2::rom rom))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical (sample (car history))))
    :in-theory (union-theories '(s14-track-two-fetch-endpoints
          acl2::tp-pins-p acl2::m5ds-next s14-public-native-pre natp
          mv-nth (:e mv-nth) (:e nfix) (:e zp) (:e binary-+) (:e equal)
          endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-every-legal-pin-prefix-from-reset-has-its-actual-two-fetch-history
  (b* ((prior (s14-public-native-high (s14-native-cold powerup) 0 1))
       ((list end end-ghost end-edge end-ref end-witness)
        (s14-track-two-fetch-endpoints history prior nil 1 rom (acl2::tp-reset) nil)))
    (implies (acl2::tp-pins-p history)
      (s14-actual-two-fetch-path-p end-witness end end-ghost end-edge rom end-ref)))
  :hints (("Goal"
    :use (acl2::m5ds-reset-establishes-exclusive-reference-service-ownership
          (:instance s14-literal-pin-prefix-keeps-its-actual-two-fetch-history
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1)) (ghost nil) (edge 1)
            (ref (acl2::tp-reset)) (witness nil)))
    :in-theory (union-theories '(s14-actual-two-fetch-path-p
          (:e acl2::tp-reset) (:e acl2::tp-get) (:e natp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
