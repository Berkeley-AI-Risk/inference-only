(in-package "SV")

(include-book "kv-write-native-ledger" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "kv-write-native-model-request" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund fq468-kv-write-guard-takes-completion (k outs)
  (and (equal (fq468-kv-write-guard-pin 'completion-valid k outs) 1)
       (equal (fq468-kv-write-guard-pin 'completion-ready k outs) 1)))

(local (defthm fq468-kv-write-native-ledger-uses-the-root-and-guard-contacts
  (let ((view (fq468-kv-write-native-ledger-view)))
    (and (equal (fq468-projection-tile-pin 'write-valid view k outs)
                (fq468-kv-write-native-pin 'write-valid k outs))
         (equal (fq468-projection-tile-pin 'write-ready view k outs)
                (fq468-kv-write-root-pin 'child-ready k outs))
         (equal (fq468-projection-tile-pin 'completion-valid view k outs)
                (fq468-kv-write-root-pin 'child-complete k outs))
         (equal (fq468-projection-tile-pin 'completion-ready view k outs)
                (fq468-kv-write-root-pin 'child-complete-ready-seen k outs))
         (equal (fq468-kv-write-descriptor view k outs)
                (fq468-kv-write-guard-descriptor k outs))))
  :hints (("Goal"
           :in-theory
           (e/d (fq468-kv-write-native-ledger-view fq468-kv-write-native-pin fq468-kv-write-root-pin
                 fq468-kv-write-guard-pin fq468-kv-write-descriptor fq468-kv-write-guard-descriptor
                 fq468-projection-tile-pin fq468-kv-write-calendar-ports-fsm-output-map
                 fq468-kv-write-shadow-ports-fsm-output-map fq468-kv-write-root-ports-fsm-output-map
                 fq468-kv-write-data-ports-fsm-output-map)
                (lhs-eval-zx lhs-eval-zx-of-cons nth))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-g50-kv-write-guard-and-cache-count-the-same-live-transfers
  (let* ((outs (fq468-outputs envs initst))
         (view (fq468-kv-write-native-ledger-view)))
    (implies (and (fq468-kv-write-root-clock k envs outs)
                  (equal (fq468-kv-write-root-pin 'terminal-seen k outs) 0))
             (and (equal (fq468-kv-write-request-taken view k outs)
                         (fq468-kv-write-guard-takes-request k outs))
                  (equal (fq468-kv-write-completion-taken view k outs)
                         (fq468-kv-write-guard-takes-completion k outs))
                  (equal (fq468-kv-write-descriptor view k outs)
                         (fq468-kv-write-guard-descriptor k outs)))))
  :hints (("Goal"
           :use (fq468-g50-kv-write-root-routes-the-serializer-into-the-integrity-guard
                 (:instance fq468-kv-write-native-ledger-uses-the-root-and-guard-contacts
                   (outs (fq468-outputs envs initst))))
           :in-theory
           (e/d (fq468-kv-write-request-taken fq468-kv-write-completion-taken
                 fq468-kv-write-guard-takes-request fq468-kv-write-guard-takes-completion)
                (fq468-outputs fq468-kv-write-native-ledger-view fq468-kv-write-root-clock
                 fq468-kv-write-native-pin fq468-kv-write-root-pin fq468-kv-write-guard-pin
                 fq468-projection-tile-pin fq468-kv-write-descriptor fq468-kv-write-guard-descriptor))
           :do-not-induct t))
  :rule-classes nil)
