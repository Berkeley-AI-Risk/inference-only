; Carry checked ISSUE operands to the actual fitted STORE clock in the common prefix.
(in-package "SV")

(include-book "native-joint-v2-prefix-induction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-slot-issued-inputs" :dir :fit14-v2-retirement :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-interval" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(defund s14-v2-prefix-keeps-the-issued-operands-p (rom prefix)
  (b* (((list prior & & & ref & & slot & & &) prefix))
    (s14-fitted-issued-slot-data-p slot rom prior ref)))

(defund s14-v2-selected-current-issue-operands-p (pins rom prefix)
  (b* (((list prior & & & ref & & slot & & &) prefix))
    (implies (and (equal (acl2::m5ds-phase pins ref) :run) (equal (acl2::tp-get :age ref) 2))
      (s14-fitted-slot-issue-data-p (car slot) (take 3 (append (caddr slot) (list (cadr pins))))
        (s14-fitted-slot-coordinates (m5d-vg-cursor-view prior))
        rom (acl2::tp-get :ram ref) (acl2::tp-get :tape ref)))))

(defthmd s14-v2-compulsory-reset-has-no-issued-slot-to-retain
  (s14-v2-prefix-keeps-the-issued-operands-p rom (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-prefix-keeps-the-issued-operands-p s14-fitted-issued-slot-data-p
          s14-v2-prefix-after-compulsory-reset (:e acl2::tp-get) (:e acl2::tp-reset)
          (:e assoc-equal) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(defthmd s14-v2-next-literal-clock-retains-the-checked-issue-data
  (implies (and (natp probe) (s14-v2-prefix-state-p :x probe rom tape prefix)
                (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                (s14-v2-prefix-keeps-the-issued-operands-p rom prefix)
                (s14-v2-selected-current-issue-operands-p pins rom prefix))
    (s14-v2-prefix-keeps-the-issued-operands-p rom (s14-v2-prefix-clock :x pins rom prefix)))
  :hints (("Goal"
    :use ((:instance s14-v2-prefix-clock-qualifies-the-record-and-preserves-the-state (bank :x))
          (:instance s14-literal-service-clock-carries-the-verified-issue-inputs
             (prior (car prefix)) (phase (cadddr prefix)) (edge (caddr prefix))
             (ref (car (cddddr prefix))) (witness (cadddr (cddddr prefix))))
          (:instance s14-aligned-public-state-reduces-service-readiness-to-numerical-clock-inputs
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
             (prior (car prefix)) (sample pins)))
    :in-theory (union-theories '(s14-v2-prefix-keeps-the-issued-operands-p
          s14-v2-selected-current-issue-operands-p s14-v2-prefix-state-p s14-v2-prefix-clock
          s14-joined-service-invariant-p s14-joint-defined-scratch-p s14-joint-public-and-storage-alignment
          (:e assoc-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-retained-issue-data-is-the-exact-current-store-result
  (b* (((list prior & & & ref & & & & & &) prefix))
    (implies (and (bitp rx) (s14-v2-prefix-state-p :x probe rom tape prefix)
                  (s14-v2-prefix-keeps-the-issued-operands-p rom prefix)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
             (loghead 64 (nth 3 (acl2::tp-get :txn ref))))))
  :hints (("Goal"
    :use ((:instance s14-the-live-running-pin-qualifies-the-intake-interval-before-testing-data
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix))))
          (:instance s14-the-recorded-issue-data-supplies-the-original-retirement-result
             (prior (car prefix)) (phase (cadddr prefix)) (ref (car (cddddr prefix)))
             (witness (cadddr (cddddr prefix)))))
    :in-theory (union-theories '(s14-v2-prefix-state-p s14-joined-service-invariant-p
           s14-v2-prefix-keeps-the-issued-operands-p s14-joint-defined-scratch-p
           s14-joint-public-and-storage-alignment (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
