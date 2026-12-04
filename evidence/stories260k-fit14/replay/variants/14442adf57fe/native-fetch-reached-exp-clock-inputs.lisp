; The age-one EXP operand is the A latch captured on the last literal pin.
(in-package "SV")

(include-book "native-fetch-reached-special-clock-inputs" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/butlast" :dir :system))

(local
 (defthmd s14-scratch-history-qualifies-its-earlier-prefix-and-final-edge
   (let ((old (s14-joint-defined-scratch-prefix bank earlier edge rom prior phase ref marks defined)))
     (implies (s14-scratch-service-history-inputs (append earlier (list pins)) edge rom prior ref)
       (and (s14-scratch-service-history-inputs earlier edge rom prior ref)
            (s14-service-numerical-clock-inputs pins rom (car old) (caddr old))
            (s14-scratch-service-data-p pins rom (car old) (caddr old)))))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank earlier edge rom prior phase ref marks defined)
     :in-theory (union-theories '(s14-scratch-service-history-inputs s14-joint-defined-scratch-prefix
           binary-append endp (:e endp) car-cons cdr-cons acl2::consp-of-append)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-qualified-scalar-history-qualifies-the-prefix-before-the-final-pin
   (implies (s14-scalar-literal-clock-history-inputs-p bank (append earlier (list pins))
              edge rom prior phase ref)
     (s14-scalar-literal-clock-history-inputs-p bank earlier edge rom prior phase ref))
   :hints (("Goal"
     :induct (s14-joint-defined-scratch-prefix bank earlier edge rom prior phase ref marks defined)
     :in-theory (union-theories '(s14-scalar-literal-clock-history-inputs-p s14-joint-defined-scratch-prefix
           binary-append endp (:e endp) car-cons cdr-cons acl2::consp-of-append)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-a-running-reached-exp-successor-has-a-prefetch-predecessor
   (b* ((rom (acl2::stories260k-fixed-rom))
        (history (append earlier (list pins)))
        (before (s14-fetch-storage-prefix :x earlier powerup))
        (old (s14-fetch-storage-prefix :x history powerup))
        (ref (caddr old)))
     (implies (and (s14-reached-special-fetch-clock-p history powerup rx)
                   (equal (nfix (acl2::tp-get :age ref)) 1))
       (and (s14-scratch-service-history-inputs earlier 1 rom
              (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
            (bitp (cadr pins))
            (acl2::m5ds-exclusive-reference-owner-p (caddr before))
            (equal (acl2::m5ds-phase pins (caddr before)) :run)
            (equal (nfix (acl2::tp-get :age (caddr before))) 0)
            (s14-native-non-exp-cursor-status-state-known (car before)))))
   :hints (("Goal"
     :use ((:instance s14-scratch-history-qualifies-its-earlier-prefix-and-final-edge
             (bank :x) (edge 1) (rom (acl2::stories260k-fixed-rom)) (phase nil)
             (prior (s14-public-native-high (s14-native-cold powerup) 0 1))
             (ref (acl2::tp-reset)) (marks nil) (defined nil))
           (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
             (bank :x) (history earlier))
           (:instance s14-reached-special-fetch-prefix-knows-kv-depth-and-the-exclusive-owner
             (history earlier))
           (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
             (bank :x) (history (append earlier (list pins))) (probe 0))
           (:instance s14-original-live-age-one-state-follows-the-same-instruction-age-zero
             (edge (1+ (len earlier))) (rom (acl2::stories260k-fixed-rom))
             (ref (caddr (s14-fetch-storage-prefix :x earlier powerup))))
           (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins (list 1 rx))
             (acl2::s (caddr (s14-fetch-storage-prefix :x (append earlier (list pins)) powerup)))))
     :in-theory (union-theories '(s14-reached-special-fetch-clock-p s14-fetch-storage-prefix
           s14-scratch-service-data-p m5ds-cache-engine-invariant acl2::m5d-engine-valid
           acl2::nfix-when-natp nfix (:e natp) (:e assoc-equal) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-age-one-exp-match-follows-from-the-qualified-prefix-and-its-final-pin
  (b* ((rom (acl2::stories260k-fixed-rom))
       (history (append earlier (list pins)))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old))
       (ref (caddr old)))
    (implies (and (s14-reached-special-fetch-clock-p history powerup rx)
                  (s14-scalar-literal-clock-history-inputs-p :a earlier 1 rom
                    (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset))
                  (equal (nfix (acl2::tp-get :age ref)) 1))
      (s14-live-original-exp-operand-bits-match-p prior ref rom)))
  :hints (("Goal"
    :use (s14-a-running-reached-exp-successor-has-a-prefetch-predecessor
          (:instance s14-old-scalar-prefix-supplies-the-dependent-exp-a
            (history earlier) (edge (1+ (len earlier))))
          (:instance s14-fetch-old-prefix-appends-the-literal-physical-and-original-clock
            (bank :x) (history earlier)))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-a-nonempty-literal-pin-list-is-its-prefix-and-final-pin
   (implies (and (true-listp history) (consp history))
     (equal (append (butlast history 1) (list (car (last history)))) history))
   :hints (("Goal"
     :induct (last history)
     :in-theory (e/d (acl2::butlast-redefinition last) (butlast))))))

(local
 (defthmd s14-age-one-reached-fetch-has-a-final-sampled-pin
   (implies (equal (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup)))) 1)
     (consp history))
   :hints (("Goal"
     :in-theory (union-theories '(s14-fetch-storage-prefix s14-joint-defined-scratch-prefix
           endp (:e acl2::tp-get) (:e acl2::tp-reset) (:e nfix) (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-exp-fetch-discharges-the-dispatcher-clock-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (true-listp history)
                  (s14-reached-special-fetch-clock-p history powerup rx)
                  (s14-scalar-literal-clock-history-inputs-p :a history 1 rom initial nil (acl2::tp-reset)))
      (s14-reached-fetch-bank-clock-inputs-p :exp history powerup rx)))
  :hints (("Goal"
    :use (s14-a-nonempty-literal-pin-list-is-its-prefix-and-final-pin
          s14-age-one-reached-fetch-has-a-final-sampled-pin
          s14-reached-special-fetch-clock-has-the-original-healthy-cursor-and-position
          (:instance s14-special-fetch-bank-selection-is-the-original-pc-and-age
            (pc (nth 2 (m5d-vg-cursor-view (car (s14-fetch-storage-prefix :x history powerup)))))
            (age (nfix (acl2::tp-get :age (caddr (s14-fetch-storage-prefix :x history powerup))))))
          (:instance s14-qualified-scalar-history-qualifies-the-prefix-before-the-final-pin
            (bank :a) (earlier (butlast history 1)) (pins (car (last history)))
            (edge 1) (rom (acl2::stories260k-fixed-rom)) (phase nil)
            (prior (s14-public-native-high (s14-native-cold powerup) 0 1)) (ref (acl2::tp-reset)))
          (:instance s14-reached-age-one-exp-match-follows-from-the-qualified-prefix-and-its-final-pin
            (earlier (butlast history 1)) (pins (car (last history)))))
    :in-theory (union-theories '(s14-reached-special-fetch-clock-p s14-reached-fetch-bank-clock-inputs-p
          (:e equal) (:e natp) (:e member-equal) (:e assoc-equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-special-fetch-inputs-discharge-the-four-dispatcher-cases
  (let ((rom (acl2::stories260k-fixed-rom))
        (initial (s14-public-native-high (s14-native-cold powerup) 0 1)))
    (implies (and (true-listp history)
                  (s14-reached-special-fetch-clock-p history powerup rx)
                  (s14-scalar-literal-clock-history-inputs-p :a history 1 rom initial nil (acl2::tp-reset)))
      (s14-reached-fetch-bank-clock-input-list-p '(:tape :kc :vc :exp) history powerup rx)))
  :hints (("Goal"
    :use (s14-reached-fetch-tape-discharges-the-dispatcher-clock-inputs
          s14-reached-fetch-k-and-v-discharge-the-dispatcher-clock-inputs
          s14-reached-exp-fetch-discharges-the-dispatcher-clock-inputs)
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-input-list-p
          (:e endp) (:e car) (:e cdr)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
