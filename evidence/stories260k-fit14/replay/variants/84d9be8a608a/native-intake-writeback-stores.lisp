(in-package "SV")

(include-book "native-joint-service-clock-obligations" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-service" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-intake-cache-sites-have-original-source-extents
   (and (equal (acl2::m5d-pc-dim 38 ell pos 0) 32)
        (equal (acl2::m5d-pc-dim 39 ell pos 0) 32)
        (equal (acl2::m5d-pc-dim 43 ell pos 0) 8)
        (equal (acl2::m5d-pc-dim 51 ell pos 0) 8)
        (equal (acl2::m5d-pc-dim 43 ell pos 1) (1+ (nfix pos)))
        (equal (acl2::m5d-pc-dim 51 ell pos 1) (1+ (nfix pos))))
   :hints (("Goal"
     :in-theory
     (enable acl2::m5d-pc-dim acl2::m5d-source-block acl2::m5d-local-blocks acl2::m5d-layout
             acl2::m5d-region-blocks acl2::m5d-source-region acl2::tp-layer acl2::tp-attend
             acl2::tp-project acl2::tp-rms acl2::tp-rope acl2::tp-block nthcdr)
     :do-not-induct t))))

(local
 (defthmd s14-intake-index-below-next-position
   (implies (and (natp j) (natp pos) (< j (1+ (nfix pos)))) (<= j pos))
   :hints (("Goal" :in-theory (enable natp nfix)))))

(local
 (defthmd s14-intake-progress-cursor-is-active
   (implies (s14-progress-domain view)
     (and (equal (nth 0 view) 1) (equal (nth 1 view) 0)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-progress-domain nth (:e nth) (:e zp)
                    (:e binary-+) car-cons cdr-cons (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-intake-live-cursor-satisfies-the-fitted-fetch-coordinates
   (let ((pc (nth 2 view)) (age (nth 3 view))
         (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
     (implies (and (s14-progress-domain view)
                   (acl2::m5d-live-coordinate-p pc age i j k ell pos limit))
       (and (natp pc) (< pc 104) (s14-fetch-source-cursor-p pc age view))))
   :hints (("Goal"
     :use (s14-intake-progress-cursor-is-active
           (:instance s14-intake-cache-sites-have-original-source-extents
             (ell (nth 7 view)) (pos (nth 8 view)))
           (:instance s14-intake-index-below-next-position
             (j (nth 5 view)) (pos (nth 8 view))))
     :cases ((equal (nth 2 view) 38) (equal (nth 2 view) 39)
             (equal (nth 2 view) 43) (equal (nth 2 view) 51))
     :in-theory (union-theories '(acl2::m5d-live-coordinate-p
                   acl2::m5d-hardware-coordinate-p s14-fetch-source-cursor-p
                   acl2::nfix-when-natp member-equal (:e member-equal) (:e endp)
                   (:e equal) (:e nfix) (:e natp) (:e <) (:e binary-+))
       (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-intake-running-cursor-supplies-the-legal-fitted-fetch-coordinates
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (and (natp pc) (< pc 104) (s14-fetch-source-cursor-p pc age view)
           (equal age (nfix (acl2::tp-get :age ref))))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          (:instance s14-intake-live-cursor-satisfies-the-fitted-fetch-coordinates
            (view (m5d-vg-cursor-view prior))))
    :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::nfix-when-natp)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-intake-service-site-number-is-in-the-observer-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(local
 (defthmd s14-intake-running-pc-is-an-original-observer-site
   (implies (and (s14-joint-service-agrees rom prior phase ref)
                 (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
     (member-equal (nth 2 (m5d-vg-cursor-view prior))
                   (reverse (s14-native-enable-site-range 104))))
   :hints (("Goal"
     :use ((:instance s14-intake-running-cursor-supplies-the-legal-fitted-fetch-coordinates
              (pins (list 1 rx)))
           (:instance s14-intake-service-site-number-is-in-the-observer-range
              (pc (nth 2 (m5d-vg-cursor-view prior))) (n 104))
           (:instance acl2::subsetp-member
             (acl2::a (nth 2 (m5d-vg-cursor-view prior)))
             (acl2::x (s14-native-enable-site-range 104))
             (acl2::y (reverse (s14-native-enable-site-range 104)))))
     :in-theory (union-theories '((:e subsetp-equal) (:e s14-native-enable-site-range) (:e reverse)
                    (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-intake-original-template-slot-ends-at-the-fitted-store-age
   (let ((txn (acl2::tp-transaction (s14-selected-entry-decoded-op pc i j k ell pos) ram rom tape)))
     (equal (1- (acl2::tp-slot (car txn))) (car (s14-effect-store-site pc))))
   :hints (("Goal"
     :in-theory (union-theories '(acl2::tp-transaction s14-selected-entry-decoded-op acl2::tp-slot
                   s14-effect-store-site member-equal car-cons cdr-cons (:e car) (:e cdr)
                   (:e equal) (:e binary-+))
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-intake-running-write-clock-is-the-fitted-retirement-age
  (let* ((view (m5d-vg-cursor-view prior)) (pc (nth 2 view)) (age (nth 3 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run))
      (equal (s14-scratch-original-write-clock rom ref)
             (equal age (car (s14-effect-store-site pc))))))
  :hints (("Goal"
    :use (s14-intake-running-service-transaction-is-the-literal-cursor-transaction
          (:instance s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-intake-original-template-slot-ends-at-the-fitted-store-age
            (pc (nth 2 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior)))
            (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-intake-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (pins (list 1 rx))))
    :in-theory (union-theories '(s14-scratch-original-write-clock (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-write-clock-uses-the-retained-original-transaction
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-scratch-original-write-clock rom ref))
    (and (s14-store-site-cursor-p (nth 2 (m5d-vg-cursor-view prior))
             (m5d-vg-cursor-view prior))
         (or (equal (nth 3 (m5d-vg-cursor-view prior)) 7)
             (equal (nth 3 (m5d-vg-cursor-view prior)) 127))
         (equal (s14-scratch-original-txn rom ref) (acl2::tp-get :txn ref))))
  :hints (("Goal"
    :use (s14-intake-running-service-transaction-is-the-literal-cursor-transaction
          s14-intake-running-write-clock-is-the-fitted-retirement-age
          (:instance s14-intake-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (pins (list 1 rx)))
          s14-intake-running-pc-is-an-original-observer-site
          (:instance s14-store-site-gives-a-real-register-or-array-port-and-an-original-store-age
             (pc (nth 2 (m5d-vg-cursor-view prior))) (view (m5d-vg-cursor-view prior))))
    :in-theory (union-theories '(s14-scratch-original-txn s14-fetch-source-cursor-p
                    s14-store-site-cursor-p acl2::nfix-when-natp (:e zp) (:e nfix) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; Supply the shared result clause of the existing service invariant on a
; running retirement. Keep the non-arithmetic clock inputs explicit.
(defthmd s14-intake-writeback-discharges-the-joined-service-clock-result-clause
  (b* ((pins (list 1 rx))
       (base (s14-public-native-base 1 rx prior))
       (next (s14-public-native-high prior 1 rx))
       (age (nth 3 (m5d-vg-cursor-view prior))))
    (implies (and (bitp rx)
                  (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
                  (implies (equal (svex-eval (s14-exp-native-next-request) base) 1)
                    (integerp (s14-scalar-actual-word :a t prior)))
                  (svex-env-check-boolmasks *s14-cursor-status-without-raw-exp-masks* next)
                  (implies (equal age 127) (m5d-vg-healthy-contacts prior rx))
                  (s14-native-winner-bits-known next)
                  (m5ds-terminal-winner-input pins rom prior ref))
      (s14-joined-service-clock-obligations-p pins rom prior ref)))
  :hints (("Goal"
    :use (s14-intake-write-clock-uses-the-retained-original-transaction
          s14-intake-actual-service-retirement-samples-the-retained-original-word)
    :in-theory (union-theories '(s14-joined-service-clock-obligations-p
                    car-cons cdr-cons (:e bitp) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-writeback-is-the-ordinary-scratch-input-at-its-bank-width
  (let* ((layout (assoc-eq bank acl2::*s14-scratch-layout*))
         (value (nth 3 (s14-scratch-original-txn rom ref))))
    (implies (and layout (natp width) (<= width 64) (<= width (cadddr layout))
                  (integerp value)
                  (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx))
      (equal (s14-scratch-logical-write-word bank width prior rx) (loghead width value))))
  :hints (("Goal"
    :use (s14-intake-actual-service-retirement-samples-the-retained-original-word
          s14-every-native-ordinary-store-word-is-its-true-low-result-bus
          (:instance s14-writeback-low-slice-is-the-original-word-at-its-physical-width
            (n width) (value (nth 3 (s14-scratch-original-txn rom ref)))))
    :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
                    s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
                    car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-intake-sampled-concat-associates-at-a-single-bit
   (implies (and (natp n) (4vec-p c))
     (equal (4vec-concat (1+ n) (4vec-concat 1 a b) c)
            (4vec-concat 1 a (4vec-concat n b c))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative (w1 (1+ n)) (w2 1)))
     :cases ((equal n 0))
     :in-theory (e/d (2vec-p 2vec->val 2vec 4vec 4vec->upper 4vec->lower
                      4vec-concat-of-0)
                     (4vec-concat 4vec-concat-associative))
     :do-not-induct t))))

(local
 (defthmd s14-intake-sampled-pin-word-appends-one-result-contact
   (equal (s14-winner-sampled-bus (append pins (list name)) pre)
          (4vec-concat (len pins) (s14-winner-sampled-bus pins pre)
            (4vec-concat 1 (svex-env-lookup name pre) 0)))
   :hints (("Goal" :induct (len pins)
     :in-theory (e/d (s14-winner-sampled-bus 4vec-concat-of-0)
                    (4vec-concat svex-env-lookup)))
    ("Subgoal *1/1"
     :use ((:instance s14-intake-sampled-concat-associates-at-a-single-bit
              (n (len (cdr pins))) (a (svex-env-lookup (car pins) pre))
              (b (s14-winner-sampled-bus (cdr pins) pre))
              (c (4vec-concat 1 (svex-env-lookup name pre) 0))))))))

(local
 (defthm s14-intake-result-pin-prefix-has-the-requested-width
   (equal (len (s14-scratch-address-names "result" n)) (nfix n))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names) (m5d-kv-contact-bit))))))

(local
 (defthmd s14-intake-sampled-physical-result-pins-pack-the-native-projection
   (equal (s14-winner-sampled-bus (s14-scratch-address-names "result" n) pre)
          (s14-native-store-result-projection n pre))
   :hints (("Goal" :induct (s14-scratch-address-names "result" n)
     :in-theory (e/d (s14-scratch-address-names s14-native-store-result-projection
                      s14-intake-sampled-pin-word-appends-one-result-contact)
                    (s14-winner-sampled-bus m5d-kv-contact-bit svex-env-lookup 4vec-concat)))
    ("Subgoal *1/1" :expand ((s14-winner-sampled-bus nil pre))))))

(local
 (defthmd s14-intake-every-real-scalar-input-uses-its-fitted-result-pins
   (let ((pins (nth 7 (s14-scalar-native-lane bank))))
     (implies (assoc-eq bank *s14-physical-scalar-registers*)
       (and (<= (len pins) 64)
            (equal pins (s14-scratch-address-names "result" (len pins))))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scalar-native-lane (:e s14-native-strobe-catalog)
                    assoc-equal (:e equal) (:e consp) (:e nth) (:e len) (:e <)
                    (:e s14-scratch-address-names) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-intake-writeback-is-the-actual-scalar-store-input-at-its-width
  (let ((width (len (nth 7 (s14-scalar-native-lane bank))))
        (value (nth 3 (s14-scratch-original-txn rom ref))))
    (implies (and (assoc-eq bank *s14-physical-scalar-registers*) (integerp value)
                  (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx))
      (equal (caddr (s14-scalar-clock-word bank prior 1 rx)) (loghead width value))))
  :hints (("Goal"
    :use (s14-intake-actual-service-retirement-samples-the-retained-original-word
          s14-intake-every-real-scalar-input-uses-its-fitted-result-pins
          (:instance s14-intake-sampled-physical-result-pins-pack-the-native-projection
            (n (len (nth 7 (s14-scalar-native-lane bank))))
            (pre (s14-public-native-pre prior 1 rx)))
          (:instance s14-writeback-low-slice-is-the-original-word-at-its-physical-width
            (n (len (nth 7 (s14-scalar-native-lane bank))))
            (value (nth 3 (s14-scratch-original-txn rom ref)))))
    :in-theory (union-theories '(s14-scalar-clock-word s14-public-native-pre s14-native-observed-rise
                    s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
                    (:t len) natp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-writeback-kv-input-follows-the-original-result-contacts
   (equal (m5d-rkv-store-data width prior rx)
          (s14-native-store-result-projection width
             (mv-nth 1 (s14-native-half-clock prior 0 1 rx nil))))
   :hints (("Goal"
     :induct (m5d-rkv-store-data width prior rx)
     :in-theory (union-theories '(m5d-rkv-store-data s14-native-store-result-projection
                 m5d-kv-original-result-bit m5d-kv-board-low mv-nth
                 (:e mv-nth) (:e zp) (:e binary-+) (:e 4vec-concat) car-cons cdr-cons)
        (theory 'minimal-theory))))))

(defthmd s14-intake-writeback-feeds-the-original-16-bit-kv-store-word
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-scratch-original-write-clock rom ref)
                (integerp (nth 3 (acl2::tp-get :txn ref)))
                (s14-intake-service-retirement-inputs-p
                  entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx))
    (equal (m5d-rkv-store-data 16 prior rx) (loghead 16 (nth 3 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use (s14-intake-write-clock-uses-the-retained-original-transaction
          s14-intake-actual-service-retirement-samples-the-retained-original-word
          (:instance s14-writeback-kv-input-follows-the-original-result-contacts (width 16))
          (:instance s14-writeback-low-slice-is-the-original-word-at-its-physical-width
            (n 16) (value (nth 3 (acl2::tp-get :txn ref)))))
    :in-theory (union-theories '(s14-public-native-pre s14-native-observed-rise
                    s14-half-clock-has-pair-shape mv-nth (:e mv-nth) (:e zp) (:e binary-+)
                    (:e natp) (:e <) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defun s14-intake-store-lane-shape-p (lane)
   (let ((width (len (nth 7 lane))))
     (and (posp width) (<= width 64)
          (equal (nth 7 lane) (s14-scratch-address-names "result" width))
          (equal (nth 8 lane) 1)))))

(local
 (defun s14-intake-store-lanes-use-the-signed-result-p (ports)
   (if (endp ports) t
     (and (s14-intake-store-lane-shape-p (nth (car ports) acl2::*s14-native-event-lanes*))
          (s14-intake-store-lanes-use-the-signed-result-p (cdr ports))))))

(local (assert-event (s14-intake-store-lanes-use-the-signed-result-p
                       (s14-native-enable-site-range 27))))

(local
 (defthmd s14-intake-selected-store-lane-uses-the-signed-result
   (implies (and (s14-intake-store-lanes-use-the-signed-result-p ports)
                 (member-equal port ports))
     (s14-intake-store-lane-shape-p (nth port acl2::*s14-native-event-lanes*)))
   :hints (("Goal" :induct (len ports)
     :in-theory (union-theories '(s14-intake-store-lanes-use-the-signed-result-p
                    (:induction len) member-equal endp)
       (theory 'minimal-theory))))))

(local
 (defthmd s14-intake-signed-store-value-fits-its-sampled-width
   (implies (and (posp width) (signed-byte-p width value))
     (and (integerp value) (equal (logext width (loghead width value)) value)))
   :hints (("Goal"
     :use ((:instance bitops::cancel-loghead-under-logext
              (acl2::m width) (acl2::n width) (acl2::x value)))
     :in-theory (disable loghead logext signed-byte-p bitops::cancel-loghead-under-logext)
     :do-not-induct t))))

(local
 (defthmd s14-intake-low-store-word-is-natural
   (natp (loghead width value))
   :hints (("Goal" :in-theory (enable natp)))))

(local
 (defthmd s14-intake-known-result-supplies-any-fitted-signed-store-lane
   (let* ((width (len (nth 7 lane))) (pre (s14-public-native-pre prior 1 rx)))
     (implies (and (s14-intake-store-lane-shape-p lane) (signed-byte-p width value)
                   (equal (s14-native-store-result-projection 64 pre) (loghead 64 value)))
       (equal (s14-lane-word lane t pre) value)))
   :hints (("Goal"
     :use ((:instance s14-intake-signed-store-value-fits-its-sampled-width
              (width (len (nth 7 lane))))
           (:instance s14-intake-low-store-word-is-natural
              (width (len (nth 7 lane))))
           (:instance s14-writeback-low-slice-is-the-original-word-at-its-physical-width
              (n (len (nth 7 lane)))))
     :in-theory (union-theories '(s14-intake-store-lane-shape-p s14-lane-word
                    (:e posp) natp (:t loghead) (:t len) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-intake-writeback-supplies-the-selected-signed-scalar-or-array-store-word
  (b* ((view (m5d-vg-cursor-view prior))
       (lane (nth (s14-store-original-port (nth 2 view) view) acl2::*s14-native-event-lanes*))
       (width (len (nth 7 lane)))
       (pre (s14-public-native-pre prior 1 rx))
       (value (nth 3 (acl2::tp-get :txn ref))))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
                  (signed-byte-p width value))
      (equal (s14-lane-word lane t pre) value)))
  :hints (("Goal"
    :use (s14-intake-running-pc-is-an-original-observer-site
          s14-intake-write-clock-uses-the-retained-original-transaction
          s14-intake-actual-service-retirement-samples-the-retained-original-word
          (:instance s14-store-site-gives-a-real-register-or-array-port-and-an-original-store-age
             (pc (nth 2 (m5d-vg-cursor-view prior))) (view (m5d-vg-cursor-view prior)))
          (:instance s14-intake-selected-store-lane-uses-the-signed-result
             (ports (s14-native-enable-site-range 27))
             (port (s14-store-original-port (nth 2 (m5d-vg-cursor-view prior))
                     (m5d-vg-cursor-view prior))))
          (:instance s14-intake-known-result-supplies-any-fitted-signed-store-lane
            (lane (nth (s14-store-original-port (nth 2 (m5d-vg-cursor-view prior))
                         (m5d-vg-cursor-view prior)) acl2::*s14-native-event-lanes*))
            (value (nth 3 (acl2::tp-get :txn ref)))))
    :in-theory (union-theories '((:e s14-intake-store-lanes-use-the-signed-result-p)
                    (:e s14-native-enable-site-range))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-writeback-discharges-the-v2-nonterminal-store-payload
  (b* ((view (m5d-vg-cursor-view prior))
       (lane (nth (s14-store-original-port (nth 2 view) view) acl2::*s14-native-event-lanes*)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view))
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
                  (signed-byte-p (len (nth 7 lane)) (nth 3 (acl2::tp-get :txn ref)))
                  (equal (s14-lane-address lane t (s14-public-native-pre prior 1 rx))
                         (nth 2 (acl2::tp-get :txn ref))))
      (s14-effect-history-store-ready prior rx ref)))
  :hints (("Goal"
    :use (s14-intake-write-clock-uses-the-retained-original-transaction
          s14-intake-writeback-supplies-the-selected-signed-scalar-or-array-store-word)
    :in-theory (union-theories '(s14-effect-history-store-ready)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The service induction can use its already-proved bus equality directly.
(defthmd s14-original-retirement-bus-and-destination-supply-the-exact-v2-store
  (b* ((view (m5d-vg-cursor-view prior))
       (lane (nth (s14-store-original-port (nth 2 view) view) acl2::*s14-native-event-lanes*))
       (pre (s14-public-native-pre prior 1 rx))
       (txn (acl2::tp-get :txn ref)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (not (s14-event-cursor-can-complete view))
                  (signed-byte-p (len (nth 7 lane)) (nth 3 txn))
                  (equal (s14-native-store-result-projection 64 pre) (loghead 64 (nth 3 txn)))
                  (equal (s14-lane-address lane t pre) (nth 2 txn)))
      (s14-effect-history-store-ready prior rx ref)))
  :hints (("Goal"
    :use (s14-intake-running-pc-is-an-original-observer-site
          s14-intake-write-clock-uses-the-retained-original-transaction
          (:instance s14-store-site-gives-a-real-register-or-array-port-and-an-original-store-age
             (pc (nth 2 (m5d-vg-cursor-view prior))) (view (m5d-vg-cursor-view prior)))
          (:instance s14-intake-selected-store-lane-uses-the-signed-result
             (ports (s14-native-enable-site-range 27))
             (port (s14-store-original-port (nth 2 (m5d-vg-cursor-view prior))
                     (m5d-vg-cursor-view prior))))
          (:instance s14-intake-known-result-supplies-any-fitted-signed-store-lane
            (lane (nth (s14-store-original-port (nth 2 (m5d-vg-cursor-view prior))
                         (m5d-vg-cursor-view prior)) acl2::*s14-native-event-lanes*))
            (value (nth 3 (acl2::tp-get :txn ref)))))
    :in-theory (union-theories '(s14-effect-history-store-ready
                    (:e s14-intake-store-lanes-use-the-signed-result-p)
                    (:e s14-native-enable-site-range))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-intake-pc103-keeps-the-48-bit-best-lane
   (and (equal (s14-store-original-port 103 view) 7)
        (equal (len (nth 7 (nth 7 acl2::*s14-native-event-lanes*))) 48))
   :hints (("Goal"
     :in-theory (union-theories '(s14-store-original-port (:e s14-effect-store-site)
                    (:e nth) (:e len) (:e equal))
       (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-intake-writeback-supplies-the-terminal-pc103-best-payload
  (implies (and (s14-joint-service-agrees rom prior phase ref)
                (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))
                (s14-intake-service-retirement-inputs-p
                  entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
                (signed-byte-p 48 (s14-m1-final-best ref)))
    (equal (s14-retire-best-write-value (s14-public-native-pre prior 1 rx))
           (s14-m1-final-best ref)))
  :hints (("Goal"
    :use (s14-intake-running-write-clock-is-the-fitted-retirement-age
          s14-intake-writeback-supplies-the-selected-signed-scalar-or-array-store-word
          (:instance s14-intake-pc103-keeps-the-48-bit-best-lane
            (view (m5d-vg-cursor-view prior))))
    :in-theory (union-theories '(s14-event-cursor-can-complete (:e s14-effect-store-site)
                    s14-retire-best-write-value s14-m1-final-best
                    (:e equal) (:e car) (:e nth) (:e len))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-writeback-discharges-the-v2-terminal-best-payload
  (let ((env (s14-fitted-metadata-env (s14-public-native-base 1 rx prior))))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-event-cursor-can-complete (m5d-vg-cursor-view prior))
                  (s14-effect-native-retire-p prior 1 rx)
                  (s14-m1-terminal-max-entry ref)
                  (s14-intake-service-retirement-inputs-p
                    entry r0 r1 r2 ticks holds prior rx rom ref even-prior even-edges even-rx)
                  (signed-byte-p 48 (s14-m1-final-best ref))
                  (equal (svex-env-lookup "winner" env) (s14-m1-retained-winner ref rom))
                  (equal (svex-env-lookup "length" env) (len (acl2::tp-get :tape ref))))
      (s14-effect-history-retire-ready prior rx rom ref)))
  :hints (("Goal"
    :use (s14-intake-writeback-supplies-the-terminal-pc103-best-payload)
    :in-theory (union-theories '(s14-effect-history-retire-ready)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
