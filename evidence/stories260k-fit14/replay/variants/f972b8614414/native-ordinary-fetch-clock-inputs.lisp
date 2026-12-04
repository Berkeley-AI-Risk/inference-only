(in-package "SV")

(include-book "native-ordinary-fetch-clock-sources" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-ordinary-fetch-clock-strobes" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-clock" :uncertified-okp nil
              :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-ordinary-fetch-old-clock-context-p (history powerup rx)
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (age (nfix (acl2::tp-get :age ref))))
    (and (s14-scratch-service-history-inputs history 1 rom
           (s14-public-native-high (s14-native-cold powerup) 0 1) (acl2::tp-reset))
         (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
         (bitp rx) (s14-native-non-exp-cursor-status-state-known prior)
         (or (equal age 0) (equal age 1)))))

(local
 (defthmd s14-ordinary-fetch-old-clock-context-supplies-the-joined-prefix
   (b* ((rom (acl2::stories260k-fixed-rom))
        (old (s14-fetch-storage-prefix :x history powerup)))
     (implies (s14-ordinary-fetch-old-clock-context-p history powerup rx)
       (and (s14-joint-public-and-storage-alignment rom (car old) (cadr old) (caddr old))
            (s14-original-service-cold-state-p (caddr old) (cadddr old)))))
   :hints (("Goal"
     :use ((:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
             (bank :x) (probe 0)))
     :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p
             (:e assoc-equal) (:e natp) (:e equal))
         (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthm s14-ordinary-fetch-clock-banks-are-the-two-disjoint-fitted-families
   (and (iff (member-eq bank *s14-effect-banks*)
             (or (assoc-eq bank acl2::*s14-scratch-layout*)
                 (assoc-eq bank *s14-physical-scalar-registers*)))
        (implies (member-eq bank *s14-effect-banks*)
          (and (not (member-eq bank '(:tape :kc :vc :exp :weights :rotary :rom)))
               (not (and (assoc-eq bank acl2::*s14-scratch-layout*)
                         (assoc-eq bank *s14-physical-scalar-registers*))))))
   :rule-classes nil
   :hints (("Goal"
     :in-theory (union-theories '(assoc-equal member-equal (:e equal)
                 (:e car) (:e cdr) (:e consp) (:e endp) car-cons cdr-cons)
              (theory 'minimal-theory))
     :do-not-induct t))))

(defun s14-ordinary-fetch-past-scalar-clocks-p (banks history powerup)
  (if (endp banks) t
    (and (implies (assoc-eq (car banks) *s14-physical-scalar-registers*)
           (s14-scalar-literal-clock-history-inputs-p (car banks) history 1 (acl2::stories260k-fixed-rom)
             (s14-public-native-high (s14-native-cold powerup) 0 1) nil (acl2::tp-reset)))
         (s14-ordinary-fetch-past-scalar-clocks-p (cdr banks) history powerup))))

(defthm s14-reached-ordinary-fetch-scratch-selects-the-defined-literal-row
  (b* ((old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (bank-old (s14-fetch-storage-prefix bank history powerup))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (arg (s14-ordinary-clock-argument bank pc))
       (dec (acl2::s14-cold-current-decode ref))
       (key (acl2::tp-address arg (cadr dec)))
       (probe (s14-flat-address key))
       (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (assoc-eq bank acl2::*s14-scratch-layout*)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age)))
      (and (equal age 0) (consp arg) (equal (car arg) bank)
           (member-equal arg (cddar dec))
           (natp probe)
           (acl2::s14-word-defined key marks)
           (member-equal probe (car (cddddr bank-old)))
           (equal (s14-scratch-logical-port-address bank nil prior rx) probe)
           (equal (s14-scratch-sampled-read-enable bank prior rx) 1)
           (equal (s14-probe-bit (nth 2 (s14-native-scratch-row bank)) pre) 1))))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-ordinary-fetch-old-clock-context-supplies-the-joined-prefix
          s14-ordinary-fetch-clock-banks-are-the-two-disjoint-fitted-families
          (:instance s14-all-storage-banks-observe-one-old-service-and-mark-state (left :x) (right bank))
          (:instance s14-ordinary-fetch-running-decode-selects-the-literal-source
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-ordinary-fetch-original-source-has-its-old-definition-mark
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup))) (pins (list 1 rx))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
            (arg (s14-ordinary-clock-argument bank (nth 2 (m5d-vg-cursor-view
                   (car (s14-fetch-storage-prefix :x history powerup)))))))
          (:instance s14-ordinary-fetch-selected-scratch-key-is-the-real-defined-row
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup))) (pins (list 1 rx))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup)))
            (defined (car (cddddr (s14-fetch-storage-prefix bank history powerup))))
            (arg (s14-ordinary-clock-argument bank (nth 2 (m5d-vg-cursor-view
                   (car (s14-fetch-storage-prefix :x history powerup)))))))
          (:instance s14-fetch-reached-scratch-cache-and-tape-agree-at-the-same-old-prefix
            (probe (s14-flat-address
              (acl2::tp-address (s14-ordinary-clock-argument bank (nth 2 (m5d-vg-cursor-view
                  (car (s14-fetch-storage-prefix :x history powerup)))))
                (cadr (acl2::s14-cold-current-decode (caddr (s14-fetch-storage-prefix :x history powerup))))))))
          (:instance s14-ordinary-fetch-selected-clock-asserts-its-own-native-read-enable
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p s14-joint-defined-scratch-p
          s14-ordinary-fetch-lane (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-reached-ordinary-fetch-scalar-selects-the-marked-literal-cell
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)) (marks (cadddr old))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (age (nfix (acl2::tp-get :age ref)))
       (arg (s14-ordinary-clock-argument bank pc))
       (pre (s14-public-native-pre prior 1 rx)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (assoc-eq bank *s14-physical-scalar-registers*)
                  (member-equal bank (s14-operand-fetch-banks-at-age pc age)))
      (and (equal age 0) (equal arg (list bank))
           (assoc-equal (list bank) (cadr (acl2::m5d-inflight rom ref)))
           (acl2::s14-word-defined (list bank) marks)
           (equal (car (s14-scalar-clock-word bank prior 1 rx)) 1)
           (equal (s14-probe-bit (nth 2 (s14-scalar-native-lane bank)) pre) 1))))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-ordinary-fetch-old-clock-context-supplies-the-joined-prefix
          s14-ordinary-fetch-clock-banks-are-the-two-disjoint-fitted-families
          (:instance s14-ordinary-fetch-running-decode-selects-the-literal-source
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-ordinary-fetch-scalar-singleton-is-an-original-inflight-key
            (rom (acl2::stories260k-fixed-rom)) (ref (caddr (s14-fetch-storage-prefix :x history powerup))))
          (:instance s14-ordinary-fetch-original-source-has-its-old-definition-mark
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup))) (pins (list 1 rx))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))
            (marks (cadddr (s14-fetch-storage-prefix :x history powerup))) (arg (list bank)))
          (:instance s14-ordinary-fetch-selected-clock-asserts-its-own-native-read-enable
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p s14-ordinary-fetch-lane
          s14-ordinary-fetch-scalar-key-is-its-bank (:e consp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-reached-ordinary-fetch-supplies-the-exact-bank-clock-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (member-eq bank *s14-effect-banks*)
                  (s14-joint-service-sample-ready (list 1 rx) rom prior ref)
                  (s14-ordinary-fetch-past-scalar-clocks-p (list bank) history powerup))
      (s14-reached-fetch-bank-clock-inputs-p bank history powerup rx)))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-ordinary-fetch-clock-banks-are-the-two-disjoint-fitted-families
          s14-reached-ordinary-fetch-scratch-selects-the-defined-literal-row
          s14-reached-ordinary-fetch-scalar-selects-the-marked-literal-cell)
    :in-theory (union-theories '(s14-reached-fetch-bank-clock-inputs-p s14-ordinary-clock-argument
          s14-ordinary-fetch-past-scalar-clocks-p
          (:e member-equal) member-equal (:e equal) (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-reached-ordinary-fetch-supplies-the-exact-list-of-bank-clock-inputs
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (subsetp-equal banks *s14-effect-banks*)
                  (s14-joint-service-sample-ready (list 1 rx) rom prior ref)
                  (s14-ordinary-fetch-past-scalar-clocks-p banks history powerup))
      (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx)))
  :rule-classes nil
  :hints (("Goal"
    :induct (len banks)
    :in-theory (union-theories '((:induction len) s14-reached-fetch-bank-clock-input-list-p
          s14-ordinary-fetch-past-scalar-clocks-p endp car-cons cdr-cons
          (:e endp) (:e consp) acl2::subsetp-car-member acl2::subsetp-implies-subsetp-cdr)
       (theory 'minimal-theory)))
   ("Subgoal *1/1"
    :use ((:instance s14-reached-ordinary-fetch-supplies-the-exact-bank-clock-inputs (bank (car banks))))
    :expand ((s14-ordinary-fetch-past-scalar-clocks-p banks history powerup)
             (s14-ordinary-fetch-past-scalar-clocks-p (list (car banks)) history powerup)
             (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx))
    :do-not '(preprocess) :do-not-induct t)))

(defthm s14-reached-ordinary-fetch-inputs-use-the-established-live-clock-readiness
  (b* ((rom (acl2::stories260k-fixed-rom))
       (old (s14-fetch-storage-prefix :x history powerup))
       (prior (car old)) (ref (caddr old))
       (view (m5d-vg-cursor-view prior)))
    (implies (and (s14-ordinary-fetch-old-clock-context-p history powerup rx)
                  (subsetp-equal banks *s14-effect-banks*)
                  (s14-ordinary-fetch-past-scalar-clocks-p banks history powerup)
                  (s14-native-cursor-status-state-known prior)
                  (s14-native-exp-latches-binary-p 8 prior)
                  (s14-terminal-window-witness-p (s14-terminal-window-rank view) witness rom prior ref))
      (s14-reached-fetch-bank-clock-input-list-p banks history powerup rx)))
  :rule-classes nil
  :hints (("Goal"
    :use (s14-reached-ordinary-fetch-supplies-the-exact-list-of-bank-clock-inputs
          s14-ordinary-fetch-old-clock-context-supplies-the-joined-prefix
          (:instance s14-the-live-fetch-clock-is-ready-before-reading-the-selected-data
            (rom (acl2::stories260k-fixed-rom)) (prior (car (s14-fetch-storage-prefix :x history powerup)))
            (phase (cadr (s14-fetch-storage-prefix :x history powerup)))
            (ref (caddr (s14-fetch-storage-prefix :x history powerup)))))
    :in-theory (union-theories '(s14-ordinary-fetch-old-clock-context-p)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
