(in-package "SV")
(include-book "native-joint-service-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-uart-m1-greedy" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-rom" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-every-literal-original-uart-pin-is-binary
   (s14-uart-levels-known (s14-original-m1-uart-pin-history history edge rom ref))
   :hints (("Goal"
     :induct (s14-original-m1-uart-pin-history history edge rom ref)
     :in-theory (union-theories '(s14-original-m1-uart-pin-history
                    s14-uart-levels-known s14-m1-uart-pin-is-always-a-bit
                    endp car-cons cdr-cons (:e s14-uart-levels-known))
                  (theory 'minimal-theory))))))

(defthmd s14-joint-ready-board-records-carry-the-original-uart-from-powerup
  (b* ((cold (s14-native-cold powerup))
       (after (s14-public-native-high cold 0 1))
       (initial (acl2::tp-reset))
       (records (acl2::stories260k-board-run-from-reset powerup history))
       (levels (s14-original-m1-uart-pin-history history 1 rom initial)))
    (implies (s14-joint-service-history-ready history 1 rom after initial)
      (and (consp records)
           (equal (car records) '(((:uart-tx . 1)) ((:reset))))
           (s14-uart-records-carry-pins (cdr records) levels))))
  :hints (("Goal"
    :use (s14-compulsory-physical-reset-is-the-first-inference-only-record
          s14-compulsory-reset-starts-the-joint-storage-and-uart-history
          (:instance s14-every-literal-original-uart-pin-is-binary
             (edge 1) (ref (acl2::tp-reset)))
          (:instance s14-native-uart-wire-idles-on-every-compulsory-reset
             (prior (s14-native-cold powerup)) (rx 1))
          (:instance s14-each-native-record-contains-the-authentic-posted-pin
             (samples (cons '(0 1) history)) (registers (s14-native-cold powerup))
             (edge 0) (ghost nil)))
    :expand ((s14-native-uart-pin-history (cons '(0 1) history) (s14-native-cold powerup)))
    :in-theory (union-theories '(acl2::stories260k-board-run-from-reset
                    s14-uart-levels-known s14-uart-records-carry-pins endp
                    (:e bitp) (:e car) (:e cdr) car-cons cdr-cons)
                 (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-joint-history-removes-the-already-proved-greedy-clause
   (equal (s14-m1-v2-effects-and-commits history records edge rom ref)
          (and (acl2::m5d-reference-history-commits-fresh-p history edge rom ref)
               (s14-m1-v2-literal-effect-history history records edge rom ref)))
   :hints (("Goal"
     :induct (s14-m1-v2-literal-effect-history history records edge rom ref)
     :in-theory (union-theories '(s14-m1-v2-literal-effect-history s14-m1-v2-effects-and-commits
                 acl2::m5d-reference-history-commits-fresh-p endp car-cons cdr-cons)
               (theory 'minimal-theory))))))

(defthmd s14-joint-ready-board-needs-only-the-remaining-literal-effects
  (b* ((records (acl2::stories260k-board-run-from-reset powerup history))
       (after (s14-public-native-high (s14-native-cold powerup) 0 1))
       (initial (acl2::tp-reset))
       (rom (acl2::stories260k-fixed-rom)))
    (implies (s14-joint-service-history-ready history 1 rom after initial)
      (equal (and (consp records)
                  (equal (car records) '(((:uart-tx . 1)) ((:reset))))
                  (acl2::tp-v2-matches history (cdr records) 1 rom initial))
             (s14-m1-v2-literal-effect-history history (cdr records) 1 rom initial))))
  :hints (("Goal"
    :use ((:instance s14-joint-ready-board-records-carry-the-original-uart-from-powerup
             (rom (acl2::stories260k-fixed-rom)))
          (:instance s14-the-original-m1-v2-record-predicate-is-exactly-pins-effects-and-commits
             (edge 1) (rom (acl2::stories260k-fixed-rom)) (s (acl2::tp-reset))
             (records (cdr (acl2::stories260k-board-run-from-reset powerup history))))
          (:instance s14-joint-history-removes-the-already-proved-greedy-clause
             (edge 1) (rom (acl2::stories260k-fixed-rom)) (ref (acl2::tp-reset))
             (records (cdr (acl2::stories260k-board-run-from-reset powerup history))))
          (:instance acl2::m5d-all-service-commits-from-reset-are-fresh-greedy
             (acl2::history history) (acl2::rom (acl2::stories260k-fixed-rom))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
