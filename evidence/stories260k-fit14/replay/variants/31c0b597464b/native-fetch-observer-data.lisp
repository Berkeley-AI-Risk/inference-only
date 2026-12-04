(in-package "SV")

(include-book "native-fetch-observer-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-tape-row" :dir :fit14-fetch-tape
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-exp-literal-rows" :dir :fit14-fetch-rom
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-intake-kv-fetch" :dir :fit14-fetch-kv-contacts
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-fetch-history-only-active-row-for-a-lane
   (let* ((rows (s14-active-physical-rows lanes idx nil pre post))
          (row (assoc-equal (car lane) rows)))
     (implies (and (member-equal lane lanes)
                   (equal (s14-probe-bit (nth 2 lane) pre) 1)
                   (no-duplicatesp-equal (strip-cars rows)))
              (and row
                   (equal (nth 2 row) (s14-lane-address lane nil pre))
                   (equal (nth 3 row) (s14-lane-word lane nil post)))))
   :hints (("Goal" :induct (s14-row-mask-induction lanes idx)
            :in-theory (e/d (s14-row-mask-induction s14-active-physical-rows
                              member-equal assoc-equal strip-cars no-duplicatesp-equal)
                             (s14-probe-bit s14-lane-address s14-lane-word nth))))))

(defthmd s14-fetch-history-active-lane-delivers-its-address-and-word-to-the-table
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (row (assoc-equal (car lane) (s14-fetch-observer-table-rows pc age prior rx))))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (member-equal lane acl2::*s14-native-event-lanes*)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
        (and row
             (equal (nth 2 row) (s14-lane-address lane nil pre))
             (equal (nth 3 row) (s14-lane-word lane nil post)))))
  :hints (("Goal"
           :use (s14-fetch-observer-qualified-phases-sample-the-checked-rows
                 (:instance s14-fetch-history-only-active-row-for-a-lane
                   (lanes acl2::*s14-native-event-lanes*) (idx 0)
                   (pre (s14-public-native-pre prior 1 rx))
                   (post (s14-public-native-post prior 1 rx))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p s14-effect-real-fetch-rows)
                                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-single-argument-provider-from-the-active-lane
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (pre (s14-public-native-pre prior 1 rx))
       (post (s14-public-native-post prior 1 rx))
       (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (member-equal lane acl2::*s14-native-event-lanes*)
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (equal (s14-fetch-history-bank-arguments (car lane) positions)
                         (list (list (s14-lane-address lane nil pre)
                                     (s14-lane-word lane nil post)))))
      (s14-fetch-history-bank-provider-p (car lane) positions
        (s14-fetch-observer-table-rows pc age prior rx))))
  :hints (("Goal"
           :use s14-fetch-history-active-lane-delivers-its-address-and-word-to-the-table
           :in-theory (union-theories '(s14-fetch-history-bank-provider-p
                 s14-fetch-history-row-matches-arguments (:e endp) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(local
 (defthm s14-fetch-history-removing-other-bank-preserves-row-lookup
   (implies (not (equal bank (car row)))
            (equal (assoc-equal bank (remove1-equal row rows))
                   (assoc-equal bank rows)))
   :hints (("Goal" :induct (remove1-equal row rows)
            :in-theory (enable assoc-equal remove1-equal)))))

(defthmd s14-fetch-history-order-preserves-row-lookup
  (equal (assoc-equal bank (s14-order-physical-reads roles rows))
         (assoc-equal bank rows))
  :hints (("Goal" :induct (s14-order-physical-reads roles rows)
           :in-theory (enable s14-order-physical-reads))))

(defthmd s14-fetch-history-table-providers-are-invariant-under-row-order
  (equal (s14-fetch-history-bank-provider-p bank positions (s14-order-physical-reads roles rows))
         (s14-fetch-history-bank-provider-p bank positions rows))
  :hints (("Goal" :use s14-fetch-history-order-preserves-row-lookup
                   :in-theory (union-theories '(s14-fetch-history-bank-provider-p)
                                               (theory 'minimal-theory)))))

(local
 (defthmd s14-fetch-history-one-selected-bank-is-the-bank-argument-list
   (equal (s14-fetch-history-select-by-bank positions (list bank))
          (s14-fetch-history-bank-arguments bank positions))
   :hints (("Goal" :induct (len positions)
            :in-theory (enable s14-fetch-history-select-by-bank s14-fetch-history-bank-arguments)))))

(defthmd s14-fetch-history-single-bank-phase-has-exactly-its-original-arguments
  (let* ((pc (nth 2 (m5d-vg-cursor-view prior)))
         (age (nfix (acl2::tp-get :age ref)))
         (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (s14-operand-fetch-banks-at-age pc age) (list bank)))
      (equal (s14-fetch-history-bank-arguments bank positions)
             (s14-fetch-m1-phase-arguments ref (acl2::stories260k-fixed-rom)))))
  :hints (("Goal"
           :use (s14-fetch-history-sampled-banks-select-the-literal-reference-arguments
                 s14-fetch-history-table-rows-have-the-scheduled-banks
                 (:instance s14-fetch-history-row-selection-is-its-scheduled-bank-selection
                   (positions (s14-fetch-history-positions-at-clock prior ref))
                   (rows (s14-fetch-observer-table-rows (nth 2 (m5d-vg-cursor-view prior))
                           (nfix (acl2::tp-get :age ref)) prior rx))
                   (banks (list bank)))
                 (:instance s14-fetch-history-one-selected-bank-is-the-bank-argument-list
                   (positions (s14-fetch-history-positions-at-clock prior ref))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess) :do-not-induct t)))

; The remaining EXP inputs are the qualified selected operand and its
; equality to the original A cell. The selected low/endpoint row is physical.
(defund s14-fetch-history-exp-selected-input-p (prior rx ref)
  (and (s14-fetch-exp-qualified-request-p prior rx)
       (s14-fetch-exp-operand-matches-the-original-read prior rx ref)))

(defthmd s14-fetch-history-exp-qualifier-and-selected-a-supply-the-literal-row
  (b* ((pc (nth 2 (m5d-vg-cursor-view prior)))
       (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (nfix (acl2::tp-get :age ref)) 1)
                  (or (equal pc 48) (equal pc 76))
                  (s14-fetch-history-exp-selected-input-p prior rx ref))
      (s14-fetch-history-bank-provider-p :exp positions
        (s14-fetch-observer-table-rows pc 1 prior rx))))
  :hints (("Goal" :cases ((equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096))
           :use (s14-fetch-literal-age-one-lut-phase-is-its-clamped-exp-read
                 (:instance s14-fetch-history-single-bank-phase-has-exactly-its-original-arguments
                   (bank :exp))
                 s14-fetch-history-aligned-phase-has-the-literal-template-transaction
                 (:instance s14-fit14-exp-row-carries-the-clamped-address-and-original-value
                   (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
                 (:instance s14-fetch-history-single-argument-provider-from-the-active-lane
                   (lane (s14-fetch-exp-lane
                           (equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096)))))
           :in-theory (union-theories '(s14-fetch-history-exp-selected-input-p
                 s14-fetch-exp-operand-matches-the-original-read s14-fetch-exp-reference-argument
                 s14-exp-index-of min max natp nfix (:type-prescription logext)
                 (:e s14-fetch-exp-lane) (:e s14-operand-fetch-banks-at-age)
                 (:e acl2::member-equal) (:e natp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-pc-zero-tape-provider
  (b* ((view (m5d-vg-cursor-view prior))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (rom (acl2::stories260k-fixed-rom))
       (tx (acl2::m5d-cursor-transaction 0 i j k ell pos ram rom tape))
       (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (equal view (list 1 0 0 0 i j k ell pos limit))
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (s14-progress-domain view)
                  (m5d-tap-read-typed prior rx) (m5d-vg-healthy-contacts prior rx)
                  (m5d-vg-uncancelled prior rx) (m5d-tap-valid-prefix tape prior)
                  (< pos (len tape)) (natp (nth pos tape))
                  (equal (s14-fetch-history-bank-arguments :tape positions)
                         (list (list (caar (cadr tx)) (cadar (cadr tx))))))
      (s14-fetch-history-bank-provider-p :tape positions
        (s14-fetch-observer-table-rows 0 0 prior rx))))
  :hints (("Goal"
           :use ((:instance s14-fit14-pc0-observer-carries-the-literal-original-copy-argument
                   (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
                   (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
                   (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
                   (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
                   (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-fetch-history-single-argument-provider-from-the-active-lane
                   (lane (s14-fetch-tape-lane))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                 (:e s14-fetch-tape-lane) (:e member-equal) (:e car) (:e cdr)
                 (:e nth) (:e zp) (:e binary-+) nth car-cons cdr-cons)
               (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-kv-provider-is-the-exact-fitted-intake-source
  (b* ((rom (acl2::stories260k-fixed-rom))
       (pc (s14-intake-kv-pc v))
       (role (s14-intake-kv-role v))
       (middle (s14-public-native-high prior 1 rx0))
       (pre (s14-public-native-pre (s14-intake-age-two-state prior rx0 rx1) 1 rx2))
       (argument (s14-intake-kv-original-argument history start rom)))
    (implies (and (s14-intake-kv-prefix-p v prior rx0 rx1 rx2 history start rom)
                  (s14-native-legal-control-statep prior) (s14-kv-depth-bits-known prior))
      (and (s14-intake-argument-p role argument
             (s14-intake-ordered-rows pc prior rx0) (s14-intake-ordered-rows pc middle rx1)
             prior rx0 rx1 rx2)
           (equal (nth 2 (s14-observed-issue-args (cadr (nth pc *s14-native-observer-roles*))
                           (s14-intake-history-addresses pc prior rx0 rx1)
                           (s14-control-sample :i pre) pre))
                  (list (car argument) (cadr argument))))))
  :hints (("Goal"
           :use ((:instance s14-intake-kv-real-fetch-and-hold-supply-the-full-cache-argument
                   (rom (acl2::stories260k-fixed-rom)))
                 (:instance s14-intake-kv-v2-issue-reconstructs-the-original-cache-argument
                   (rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory))))

(defthmd s14-fetch-history-age-zero-immutable-provider-from-fitted-rom
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (family (s14-read-bank arg))
       (env (s14-public-native-base 1 rx prior))
       (pre (s14-public-native-pre prior 1 rx))
       (bank (s14-fetch-bank-at-board-cut pc 0 env))
       (lane (if (eq family :weights) (s14-fetch-weight-lane bank) (s14-fetch-rotary-lane)))
       (address (s14-fetch-clock-template-rom-address arg prior))
       (word (acl2::tp-read address (acl2::tp-get :ram ref)
                (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref)))
       (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (nfix (acl2::tp-get :age ref)) 0)
                  (equal (nth 3 view) 0)
                  (eq (car arg) :rom)
                  (member-equal arg (cddr (nth pc *s14-pc-insns*)))
                  (not (member-eq (car (nth pc *s14-pc-insns*)) '(:embed :lut)))
                  (member-eq family '(:weights :rotary))
                  (member-equal lane acl2::*s14-native-event-lanes*)
                  (eq (car lane) family)
                  (s14-fetch-address-clock-selected-p family prior rx)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks family))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (if (eq family :weights)
                      (and (eq (s14-effect-fetch-bank-family pc 0) :weights)
                           (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                           (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank)))
                    (svex-env-boolmasks-ok env (s14-fetch-rotary-observation-masks)))
                  (equal (s14-fetch-history-bank-arguments family positions)
                         (list (list address word))))
      (s14-fetch-history-bank-provider-p family positions
        (s14-fetch-observer-table-rows pc 0 prior rx))))
  :hints (("Goal"
           :cases ((equal (s14-read-bank arg) :weights) (equal (s14-read-bank arg) :rotary))
           :use (s14-fit14-active-age-zero-immutable-row-routes-a-literal-original-phase-argument
                 (:instance s14-fetch-history-single-argument-provider-from-the-active-lane
                   (lane (if (eq (s14-read-bank arg) :weights)
                             (s14-fetch-weight-lane
                               (s14-fetch-bank-at-board-cut (nth 2 (m5d-vg-cursor-view prior)) 0
                                 (s14-public-native-base 1 rx prior)))
                           (s14-fetch-rotary-lane)))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                         (:e s14-fetch-rotary-lane) (:e car) (:e equal) (:e member-equal)
                         car-cons cdr-cons)
                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-fetch-history-age-one-embedding-provider-from-fitted-rom
  (b* ((view (m5d-vg-cursor-view prior))
       (env (s14-public-native-base 1 rx prior))
       (bank (s14-fetch-bank-at-board-cut 1 1 env))
       (lane (s14-fetch-weight-lane bank))
       (pre (s14-public-native-pre prior 1 rx))
       (positions (s14-fetch-history-positions-at-clock prior ref)))
    (implies (and (s14-fetch-qualified-observer-phase-p prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (equal (nfix (acl2::tp-get :age ref)) 1)
                  (equal (nth 2 view) 1) (equal (nth 3 view) 1) (natp (nth 4 view))
                  (member-equal lane acl2::*s14-native-event-lanes*) (eq (car lane) :weights)
                  (s14-fetch-address-clock-selected-p :weights prior rx)
                  (s14-fetch-clock-rom-address-domain prior rx)
                  (s14-fetch-clock-token-matches-the-original-read prior rx
                    (acl2::tp-get :ram ref) (acl2::tp-get :tape ref))
                  (svex-env-boolmasks-ok env (s14-fetch-original-rom-address-masks :weights))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-low-address-masks))
                  (svex-env-boolmasks-ok env (s14-fetch-weight-observation-masks bank))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1))
      (s14-fetch-history-bank-provider-p :weights positions
        (s14-fetch-observer-table-rows 1 1 prior rx))))
  :hints (("Goal"
           :use (s14-fit14-active-age-one-embedding-row-carries-the-literal-original-phase-argument
                 (:instance s14-fetch-history-single-bank-phase-has-exactly-its-original-arguments (bank :weights))
                 (:instance s14-fetch-history-single-argument-provider-from-the-active-lane
                   (lane (s14-fetch-weight-lane
                           (s14-fetch-bank-at-board-cut 1 1 (s14-public-native-base 1 rx prior))))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                         (:e s14-operand-fetch-banks-at-age) car-cons cdr-cons)
                       (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))
