; Derive the selected tape and K/V FETCH inputs from the qualified old prefix.
(in-package "SV")

(include-book "native-fetch-reached-all-banks" :dir :fit14-fetch-data
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-quiet-arithmetic" :dir :fit14-health
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-tape-fetch-contact" :dir :fit14-fetch-rom
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-reached-special-fetch-clock-p (history powerup rx)
  (let* ((rom (acl2::stories260k-fixed-rom))
         (old (s14-fetch-storage-prefix :x history powerup))
         (prior (car old))
         (ref (caddr old))
         (age (nfix (acl2::tp-get :age ref))))
    (and (s14-scratch-service-history-inputs history 1 rom
           (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
         (bitp rx)
         (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
         (or (equal age 0) (equal age 1))
         (s14-native-cursor-status-state-known prior)
         (s14-native-exp-latches-binary-p 8 prior))))

(local
 (defun s14-special-fetch-schedule-checked-through (n)
   (if (zp n) t
     (let* ((pc (1- n))
            (first (s14-operand-fetch-banks-at-age pc 0))
            (second (s14-operand-fetch-banks-at-age pc 1)))
       (and (iff (member-eq :tape first) (equal pc 0))
            (iff (member-eq :kc first) (equal pc 43))
            (iff (member-eq :vc first) (equal pc 51))
            (not (member-eq :exp first))
            (not (member-eq :tape second))
            (not (member-eq :kc second))
            (not (member-eq :vc second))
            (iff (member-eq :exp second) (or (equal pc 48) (equal pc 76)))
            (s14-special-fetch-schedule-checked-through pc))))))

(local (assert-event (s14-special-fetch-schedule-checked-through 104)))

(local
 (defthmd s14-checked-prefix-of-special-fetch-schedule-fixes-each-pc-and-age
   (let ((banks (s14-operand-fetch-banks-at-age pc age)))
     (implies (and (natp pc) (natp n) (< pc n)
                   (s14-special-fetch-schedule-checked-through n)
                   (or (equal age 0) (equal age 1)))
       (and (iff (member-eq :tape banks) (and (equal age 0) (equal pc 0)))
            (iff (member-eq :kc banks) (and (equal age 0) (equal pc 43)))
            (iff (member-eq :vc banks) (and (equal age 0) (equal pc 51)))
            (iff (member-eq :exp banks) (and (equal age 1) (or (equal pc 48) (equal pc 76)))))))
   :hints (("Goal" :induct (s14-special-fetch-schedule-checked-through n)
     :in-theory (e/d (s14-special-fetch-schedule-checked-through)
                     (s14-operand-fetch-banks-at-age member-equal)))
    ("Subgoal *1/2" :cases ((equal pc (1- n)))))))

(defthmd s14-special-fetch-bank-selection-is-the-original-pc-and-age
  (let ((banks (s14-operand-fetch-banks-at-age pc age)))
    (implies (and (natp pc) (< pc 104) (or (equal age 0) (equal age 1)))
      (and (iff (member-eq :tape banks) (and (equal age 0) (equal pc 0)))
           (iff (member-eq :kc banks) (and (equal age 0) (equal pc 43)))
           (iff (member-eq :vc banks) (and (equal age 0) (equal pc 51)))
           (iff (member-eq :exp banks) (and (equal age 1) (or (equal pc 48) (equal pc 76)))))))
  :hints (("Goal"
    :use ((:instance s14-checked-prefix-of-special-fetch-schedule-fixes-each-pc-and-age (n 104)))
    :in-theory (union-theories '((:e s14-special-fetch-schedule-checked-through) (:e natp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-special-fetch-clock-has-the-original-healthy-cursor-and-position
  (let* ((old (s14-fetch-storage-prefix :x history powerup))
         (prior (car old))
         (ref (caddr old))
         (view (m5d-vg-cursor-view prior)))
    (implies (s14-reached-special-fetch-clock-p history powerup rx)
      (and (natp (nth 2 view)) (< (nth 2 view) 104)
           (equal (nth 3 view) (nfix (acl2::tp-get :age ref)))
           (natp (nth 8 view)) (< (nth 8 view) (len (acl2::tp-get :tape ref)))
           (s14-native-legal-control-statep prior)
           (m5d-rkv-healthy-clock prior rx)
           (m5d-vg-healthy-contacts prior rx)
           (m5d-vg-uncancelled prior rx))))
  :hints (("Goal"
    :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix (bank :x) (probe 0))
          (:instance s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
            (pins (list 1 rx)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-aligned-ordinary-running-age-is-healthy-from-the-actual-binary-status
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-reached-special-fetch-clock-p s14-joint-public-and-storage-alignment
          acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p acl2::nfix-when-natp
          m5d-rkv-healthy-clock (:e nfix) (:e natp) (:e assoc-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-a-reached-token-list-types-each-admitted-tape-entry
   (implies (and (acl2::m5dp-token-list-p tape) (natp pos) (< pos (len tape)))
     (unsigned-byte-p 9 (nth pos tape)))
   :hints (("Goal" :induct (nth pos tape)
     :in-theory (enable acl2::m5dp-token-list-p nth)))))

(defthmd s14-the-admitted-tape-entry-at-the-reached-fetch-is-a-nine-bit-token
  (let* ((old (s14-fetch-storage-prefix :x history powerup))
         (prior (car old))
         (ref (caddr old))
         (pos (nth 8 (m5d-vg-cursor-view prior))))
    (implies (and (natp pos) (< pos (len (acl2::tp-get :tape ref))))
      (unsigned-byte-p 9 (nth pos (acl2::tp-get :tape ref)))))
  :hints (("Goal"
    :use ((:instance acl2::m5dp-original-tape-from-reset-contains-only-9-bit-vocabulary-tokens
            (acl2::history history) (acl2::edge 1))
          (:instance s14-fetch-storage-prefix-has-the-original-service-endpoint (bank :x))
          (:instance s14-a-reached-token-list-types-each-admitted-tape-entry
            (pos (nth 8 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (tape (acl2::tp-get :tape (caddr (s14-fetch-storage-prefix :x history powerup))))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-legal-service-and-original-position-type-the-actual-tape-read
   (implies (and (m5d-rkv-healthy-clock prior rx) (s14-native-legal-control-statep prior)
                 (natp (nth 8 (m5d-vg-cursor-view prior))))
     (m5d-tap-read-typed prior rx))
   :hints (("Goal"
     :use (m5ds-public-controller-and-the-old-cursor-position-type-every-real-tape-fetch-contact
           s14-checked-cursor-masks-supply-the-shared-kv-running-premise
           (:instance s14-exp-covered-mask-rows-supply-a-known-environment
             (needed (m5d-tap-port-mask :read 0)) (supplied (m5d-vg-mask 0))
             (env (s14-public-native-base 1 rx prior))))
     :in-theory (union-theories '(m5d-tap-read-typed m5d-tap-direct-read-typed m5d-tap-known-port natp
           m5d-rkv-healthy-clock s14-kv-shared-running-controls-known
           (:e m5d-tap-port-mask) (:e m5d-vg-mask) (:e s14-exp-mask-rows-covered-p) (:e svar-boolmasks-p))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-qualified-scratch-prefix-preserves-fitted-kv-depth-and-original-ownership
   (let ((out (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)))
     (implies (and (s14-scratch-service-history-inputs history edge rom prior ref)
                   (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (s14-kv-depth-bits-known prior)
                   (acl2::m5ds-exclusive-reference-owner-p ref))
       (and (s14-kv-depth-bits-known (car out))
            (acl2::m5ds-exclusive-reference-owner-p (caddr out)))))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank history edge rom prior phase ref marks defined)
     :in-theory (union-theories '(s14-scratch-service-history-inputs s14-joint-defined-scratch-prefix
           endp car-cons cdr-cons)
        (theory 'minimal-theory)))
    ("Subgoal *1/2"
     :use ((:instance s14-one-actual-clock-preserves-the-joint-public-and-storage-alignment
             (pins (car history)))
           (:instance s14-legal-public-sampled-edge-preserves-kv-depth-bits
             (rst (caar history)) (rx (cadar history)))
           (:instance acl2::m5ds-each-original-service-clock-preserves-exclusive-ownership
             (acl2::pins (car history)) (acl2::s ref) (acl2::edge edge) (acl2::rom rom)))
     :in-theory (union-theories '(s14-scratch-service-history-inputs s14-joint-defined-scratch-prefix
           s14-joint-public-and-storage-alignment s14-service-numerical-clock-inputs
           acl2::m5ds-next endp mv-nth car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-special-fetch-prefix-knows-kv-depth-and-the-exclusive-owner
  (let* ((rom (acl2::stories260k-fixed-rom))
         (initial (s14-public-native-high (s14-native-cold powerup) 0 1))
         (old (s14-fetch-storage-prefix :x history powerup)))
    (implies (s14-scratch-service-history-inputs history 1 rom initial (acl2::tp-reset))
      (and (s14-kv-depth-bits-known (car old))
           (acl2::m5ds-exclusive-reference-owner-p (caddr old)))))
  :hints (("Goal"
    :use ((:instance s14-qualified-scratch-prefix-preserves-fitted-kv-depth-and-original-ownership
            (bank :x) (edge 1) (rom (acl2::stories260k-fixed-rom)) (phase nil)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
            (ref (acl2::tp-reset)) (marks nil) (defined nil))
          (:instance s14-compulsory-reset-establishes-joint-public-and-storage-alignment
            (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-kv-depth-bits-are-known-after-compulsory-reset (rx 1))
          acl2::m5ds-reset-establishes-exclusive-reference-service-ownership)
    :in-theory (union-theories '(s14-fetch-storage-prefix (:e bitp)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-fetch-tape-discharges-the-dispatcher-clock-inputs
  (implies (s14-reached-special-fetch-clock-p history powerup rx)
    (s14-reached-fetch-bank-clock-inputs-p :tape history powerup rx))
  :hints (("Goal"
    :use (s14-reached-special-fetch-clock-has-the-original-healthy-cursor-and-position
          s14-the-admitted-tape-entry-at-the-reached-fetch-is-a-nine-bit-token
          (:instance s14-legal-service-and-original-position-type-the-actual-tape-read
            (prior (car (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup)))))))
    :in-theory (union-theories '(s14-reached-special-fetch-clock-p s14-reached-fetch-bank-clock-inputs-p
          unsigned-byte-p integer-range-p natp (:e equal) (:e <))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-fetch-k-and-v-discharge-the-dispatcher-clock-inputs
  (implies (s14-reached-special-fetch-clock-p history powerup rx)
    (and (s14-reached-fetch-bank-clock-inputs-p :kc history powerup rx)
         (s14-reached-fetch-bank-clock-inputs-p :vc history powerup rx)))
  :hints (("Goal"
    :use (s14-reached-special-fetch-clock-has-the-original-healthy-cursor-and-position
          s14-reached-special-fetch-prefix-knows-kv-depth-and-the-exclusive-owner
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup)))))))
    :in-theory (union-theories '(s14-reached-special-fetch-clock-p s14-reached-fetch-bank-clock-inputs-p
          (:e equal) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
