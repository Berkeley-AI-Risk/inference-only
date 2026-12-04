; Follow one chronological state of the fitted chip and original service.
(in-package "SV")

(include-book "native-joint-arithmetic-readiness" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-fetch-agreement" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-fetch-clock-evidence" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reference-append" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(include-book "native-joint-terminal-effect-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-entry-cursor" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-v2-prefix-state-p (bank probe rom tape prefix)
  (b* (((list prior ghost edge phase ref marks defined slot fetch winner past) prefix))
    (and (natp edge)
         (equal edge (+ 1 (len past)))
         (equal ref (car (acl2::m5d-reference-cache-shadows-through
                           past 1 rom (acl2::tp-reset) nil nil)))
         (s14-joined-service-invariant-p bank probe rom tape prior phase ref marks defined)
         (s14-joined-arithmetic-state-p prior ref)
         (s14-fitted-slot-history-p slot prior ref)
         (s14-recorded-slot-entry-cursor-p slot ref)
         (s14-fitted-slot-retains-original-entry-transaction-p slot rom ref)
         (s14-actual-two-fetch-path-p fetch prior ghost edge rom ref)
         (s14-checked-two-fetch-samples-p fetch rom ref)
         (s14-slot-and-fetch-samples-agree-p slot fetch ref)
         (s14-observer-live-owner-agrees ghost ref)
         (s14-terminal-window-witness-p (s14-terminal-window-rank (m5d-vg-cursor-view prior))
           winner rom prior ref))))

(defund s14-v2-prefix-clock (bank pins rom prefix)
  (b* (((list prior ghost edge phase ref marks defined slot fetch winner past) prefix)
       (rst (car pins)) (rx (cadr pins))
       ((mv next pre post) (s14-native-observed-rise prior pins))
       ((mv & next-ghost) (s14-physical-record pre post edge ghost)))
    (list next next-ghost (1+ edge)
          (s14-routed-uart-phase-next prior phase rst rx) (acl2::m5ds-next pins edge rom ref)
          (s14-original-service-cold-marks-next pins rom ref marks)
          (s14-scratch-service-defined-next bank pins rom ref defined)
          (s14-fitted-slot-history-next pins prior ref slot)
          (s14-actual-two-fetch-path-next pins prior ghost edge ref fetch)
          (s14-terminal-window-witness-next pins edge prior ref winner)
          (append past (list pins)))))

(defund s14-v2-prefix-selected-clock-data-p (pins rom prefix)
  (b* (((list prior ghost & & ref marks & & fetch & past) prefix)
       (divider-intake (list (car fetch) (car (cddddr fetch)) (cadr (cddddr fetch)))))
    (and (s14-joined-arithmetic-selected-data-p pins rom prior ref marks)
         (s14-joined-selected-divider-intake-p pins rom prior ref past divider-intake)
         (s14-original-final-winner-issue-data-p pins rom prior ref)
         (s14-aligned-v2-payloads-except-established-retirement-p pins prior ghost rom ref)
         (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                       (member-equal (nfix (acl2::tp-get :age ref)) '(0 1)))
           (s14-checked-fetch-sample-p prior (cadr pins) ref)))))

(defund s14-v2-prefix-after-compulsory-reset (powerup)
  (list (s14-public-native-high (s14-native-cold powerup) 0 1)
        nil 1 nil (acl2::tp-reset) nil nil nil nil nil nil))

(defthmd s14-v2-prefix-state-starts-at-the-compulsory-fitted-reset
  (implies (and (assoc-eq bank acl2::*s14-scratch-layout*) (natp probe))
    (s14-v2-prefix-state-p bank probe rom tape (s14-v2-prefix-after-compulsory-reset powerup)))
  :hints (("Goal"
    :use ((:instance s14-real-service-prefix-carries-arithmetic-readiness-from-compulsory-reset
             (history nil) (witnesses nil))
          (:instance s14-physical-reset-clears-the-terminal-window-rank
             (prior (s14-native-cold powerup)) (rx 1)))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-v2-prefix-after-compulsory-reset
          s14-recorded-slot-entry-cursor-p s14-fitted-slot-retains-original-entry-transaction-p
          s14-fitted-slot-history-p s14-actual-two-fetch-path-p s14-slot-and-fetch-samples-agree-p
          s14-observer-live-owner-agrees s14-checked-two-fetch-samples-p
          s14-terminal-window-witness-p s14-joint-defined-scratch-prefix
          s14-joined-arithmetic-selected-history-p
          acl2::m5d-reference-cache-shadows-through (:e len) (:e binary-+) (:e bitp)
          (:e acl2::tp-get) (:e acl2::tp-reset) (:e endp) (:e natp)
          (:e posp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
