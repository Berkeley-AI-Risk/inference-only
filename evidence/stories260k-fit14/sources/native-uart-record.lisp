(in-package "SV")
(include-book "native-reset-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-tx-trace" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(assert-event (equal (cadr (assoc-eq :uart acl2::*s14-native-event-control*)) '("uart_tx")))
(defthmd s14-uart-control-is-the-known-physical-post-pin
 (implies (and (svex-env-p snapshot) (bitp (svex-env-lookup "uart_tx" snapshot)))
  (equal (s14-control-sample :uart snapshot) (svex-env-lookup "uart_tx" snapshot)))
 :hints (("Goal" :use ((:instance s14-reset-contact-is-real-probe-when-known (wire "uart_tx")))
      :in-theory (union-theories '(s14-control-sample s14-probe-word s14-reset-contact
         (:e assoc-eq) (:e bitp) (:e stringp) (:e car) (:e cdr) (:e endp) (:e natp)
         (:e binary-*) (:e binary-+) acl2::unicity-of-0 acl2::fix bitp (:e equal))
       (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-actual-board-record-has-exactly-two-fields-and-an-authentic-pin
 (b* ((rec (mv-nth 0 (s14-physical-record pre post edge ghost))))
  (and (true-listp rec) (equal (len rec) 2)
       (equal (car rec) (list (cons :uart-tx (s14-control-sample :uart post))))))
 :hints (("Goal" :in-theory (union-theories '(s14-physical-record s14-observe-verified-board-edge
       s14-observe-board-edge true-listp len mv-nth (:e mv-nth) (:e zp) (:e len)
       (:e true-listp) (:e binary-+) (:e consp) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-uart-projection-uses-only-the-two-sampled-input-pins
 (equal (s14-native-observed-rise prior sample) (s14-native-observed-rise prior (list (car sample) (cadr sample))))
 :hints (("Goal" :in-theory (union-theories '(s14-native-observed-rise car-cons cdr-cons) (theory 'minimal-theory))
       :do-not-induct t)))
(defthmd s14-sampled-uart-registers-and-post-snapshot-are-physical
 (and (equal (mv-nth 0 (s14-native-observed-rise prior sample))
             (s14-public-native-high prior (car sample) (cadr sample)))
      (equal (mv-nth 2 (s14-native-observed-rise prior sample))
             (s14-public-native-post prior (car sample) (cadr sample))))
 :hints (("Goal" :use (s14-uart-projection-uses-only-the-two-sampled-input-pins)
        :in-theory (union-theories '(s14-public-native-high s14-public-native-post mv-nth
             (:e zp) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-uart-rising-post-is-a-native-environment
 (svex-env-p (mv-nth 2 (s14-native-observed-rise prior sample)))
 :hints (("Goal" :use ((:instance s14-native-half-returns-environments
     (prior (mv-nth 0 (s14-native-half-clock prior 0 (car sample) (cadr sample) nil)))
     (level 1) (rst (car sample)) (rx (cadr sample)) (postp t)))
  :in-theory (union-theories '(s14-native-observed-rise s14-half-clock-has-pair-shape mv-nth
      (:e zp) (:e mv-nth) (:e binary-+) car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-fitted-clock-record-first-field-is-the-real-known-serial-output
 (b* (((mv & pre post) (s14-native-observed-rise prior sample))
      (rec (mv-nth 0 (s14-physical-record pre post edge ghost)))
      (pin (svex-env-lookup "uart_tx" (s14-public-native-post prior (car sample) (cadr sample)))))
  (implies (bitp pin)
   (and (true-listp rec) (equal (len rec) 2) (equal (car rec) (list (cons :uart-tx pin))))))
 :hints (("Goal" :use (s14-uart-rising-post-is-a-native-environment s14-sampled-uart-registers-and-post-snapshot-are-physical
      (:instance s14-uart-control-is-the-known-physical-post-pin (snapshot (mv-nth 2 (s14-native-observed-rise prior sample))))
      (:instance s14-actual-board-record-has-exactly-two-fields-and-an-authentic-pin
       (pre (mv-nth 1 (s14-native-observed-rise prior sample))) (post (mv-nth 2 (s14-native-observed-rise prior sample)))))
     :in-theory (theory 'minimal-theory) :do-not '(preprocess) :do-not-induct t)))
