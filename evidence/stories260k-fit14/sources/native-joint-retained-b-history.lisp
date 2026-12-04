; Track the original B operand through the literal pin prefix.
(in-package "SV")

(include-book "native-joint-v2-prefix-state" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fast-rotary-ready" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-port-frame" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/append" :dir :system))

(defthmd s14-retained-b-enable-is-the-measured-scalar-b-read
  (equal (svex-eval (s14-B-fetch-enable) (s14-public-native-base rst rx prior))
         (car (s14-scalar-clock-word :b prior rst rx)))
  :hints (("Goal"
    :use ((:instance s14-public-native-preedge-snapshot-is-driven-by-the-fitted-equation
             (wire "chip/service/core/b_fetch")))
    :in-theory (union-theories '(s14-B-fetch-enable s14-scalar-clock-word s14-public-native-pre
           s14-half-clock-has-pair-shape s14-native-observed-rise mv-nth (:e mv-nth) (:e zp) (:e binary-+)
           (:e s14-scalar-native-lane) (:e nth) (:e s14-public-pre-contact)
           (:e s14-arithmetic-pre-contact) (:e s14-machine-tables) (:e svex-lookup)
           (:e equal) (:e consp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-literal-b-machine-preserves-the-pin-append
   (equal (s14-B-history-actual-state prior (append history suffix))
          (s14-B-history-actual-state (s14-B-history-actual-state prior history) suffix))
   :hints (("Goal" :induct (s14-B-history-actual-state prior history)
     :in-theory (union-theories '(s14-B-history-actual-state binary-append endp
           (:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local
 (defthmd s14-retained-b-history-appends-at-its-actual-state
   (iff (s14-B-selected-fetch-history-p prior (append history suffix))
        (and (s14-B-selected-fetch-history-p prior history)
             (s14-B-selected-fetch-history-p (s14-B-history-actual-state prior history) suffix)))
   :hints (("Goal" :induct (s14-B-selected-fetch-history-p prior history)
     :in-theory (union-theories '(s14-B-selected-fetch-history-p s14-B-history-actual-state
           (:induction s14-B-selected-fetch-history-p) binary-append endp
           (:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))

(defund s14-v2-prefix-retains-known-b-p (powerup prefix)
  (let ((pins (cons '(0 1) (caddr (cddddr (cddddr prefix)))))
        (cold (s14-native-cold powerup)))
    (and (equal (car prefix) (s14-B-history-actual-state cold pins))
         (s14-B-selected-fetch-history-p cold pins))))

(defthmd s14-compulsory-reset-establishes-the-literal-retained-b-history
  (s14-v2-prefix-retains-known-b-p powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :use ((:instance s14-retained-b-enable-is-the-measured-scalar-b-read
             (prior (s14-native-cold powerup)) (rst 0) (rx 1))
          (:instance s14-physical-reset-holds-the-nine-scalar-cells-and-their-fetch-latches
             (bank :b) (prior (s14-native-cold powerup)) (rx 1)))
    :in-theory (union-theories '(s14-v2-prefix-retains-known-b-p s14-v2-prefix-after-compulsory-reset
          s14-B-selected-fetch-history-p s14-B-history-actual-state
          (:e assoc-equal) (:e equal) (:e endp) (:e bitp) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-selected-b-on-the-current-literal-pin-extends-the-same-retained-history
  (b* ((prior (car prefix)) (rst (car pins)) (rx (cadr pins))
       (env (s14-public-native-base rst rx prior)) (ce (svex-eval (s14-B-fetch-enable) env)))
    (implies (and (s14-v2-prefix-retains-known-b-p powerup prefix)
                  (bitp rst) (bitp rx) (bitp ce)
                  (implies (equal ce 1) (integerp (svex-eval (s14-B-issue-input t) env))))
      (s14-v2-prefix-retains-known-b-p powerup (s14-v2-prefix-clock bank pins rom prefix))))
  :hints (("Goal"
    :use ((:instance s14-retained-b-history-appends-at-its-actual-state
             (prior (s14-native-cold powerup)) (suffix (list pins))
             (history (cons '(0 1) (caddr (cddddr (cddddr prefix))))))
          (:instance s14-literal-b-machine-preserves-the-pin-append
             (prior (s14-native-cold powerup)) (suffix (list pins))
             (history (cons '(0 1) (caddr (cddddr (cddddr prefix))))))
          (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
             (prior (car prefix)) (sample pins)))
    :in-theory (union-theories '(s14-v2-prefix-retains-known-b-p s14-v2-prefix-clock
          s14-B-selected-fetch-history-p s14-B-history-actual-state
          acl2::append-of-cons (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-v2-prefix-has-the-known-retained-b-operand-at-issue
  (implies (s14-v2-prefix-retains-known-b-p powerup prefix)
    (integerp (svex-eval (s14-arithmetic-source-word "b")
                (s14-public-native-base 1 rx (car prefix)))))
  :hints (("Goal"
    :use ((:instance s14-B-cold-and-selected-storage-fetches-establish-the-retained-word
             (issue-rx rx) (reset-rx (cons '(0 1) (caddr (cddddr (cddddr prefix)))))))
    :in-theory (union-theories '(s14-v2-prefix-retains-known-b-p) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
