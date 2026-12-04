(in-package "SV")
(include-book "native-uart-record" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-reply-front" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-uart-records-carry-pins (records levels)
 (if (endp levels) (equal records nil)
   (and (consp records) (true-listp (car records)) (equal (len (car records)) 2)
        (equal (caar records) (list (cons :uart-tx (car levels))))
        (s14-uart-records-carry-pins (cdr records) (cdr levels)))))
(defun s14-uart-levels-known (levels)
 (if (endp levels) t
    (and (bitp (car levels)) (s14-uart-levels-known (cdr levels)))))
(defthmd s14-m1-uart-pin-is-always-a-bit
 (bitp (acl2::tp-tx-pin tx))
 :hints (("Goal" :in-theory (enable acl2::tp-tx-pin bitp) :do-not-induct t)))
(defthmd s14-m1-uart-trace-selects-known-levels
 (s14-uart-levels-known (s14-uart-reference-trace tx words))
 :hints (("Goal" :induct (s14-uart-reference-trace tx words)
          :in-theory (union-theories '(s14-uart-reference-trace s14-uart-levels-known s14-m1-uart-pin-is-always-a-bit
                 endp car-cons cdr-cons (:e s14-uart-levels-known)) (theory 'minimal-theory)))))
(defthmd s14-each-native-record-contains-the-authentic-posted-pin
 (implies (s14-uart-levels-known (s14-native-uart-pin-history samples registers))
    (s14-uart-records-carry-pins (s14-physical-history samples registers ghost edge)
                                 (s14-native-uart-pin-history samples registers)))
 :hints (("Goal" :induct (s14-physical-history samples registers ghost edge)
          :in-theory (union-theories '(s14-physical-history) (theory 'minimal-theory)))
 ("Subgoal *1/1" :in-theory (union-theories '(s14-physical-history s14-native-uart-pin-history
        (:e s14-uart-records-carry-pins)) (theory 'minimal-theory)))
 ("Subgoal *1/2" :use ((:instance s14-fitted-clock-record-first-field-is-the-real-known-serial-output
                   (prior registers) (sample (car samples)))
                 (:instance s14-sampled-uart-registers-and-post-snapshot-are-physical
                   (prior registers) (sample (car samples))))
  :in-theory (union-theories '(s14-uart-records-carry-pins s14-uart-levels-known s14-native-uart-pin-history
          s14-physical-history endp car-cons cdr-cons mv-nth (:e mv-nth) (:e zp) (:e binary-+))
                (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-stories260k-board-records-refine-the-decoded-public-uart-history
 (b* ((cold (s14-native-cold powerup)) (after (s14-public-native-high cold 0 1))
      (records (acl2::stories260k-board-run-from-reset powerup history))
      (levels (s14-uart-reference-trace nil (s14-native-decoded-response-stream history after))))
  (implies (s14-reply-control-invariants history after)
    (and (consp records)
         (equal (car records) '(((:uart-tx . 1)) ((:reset))))
         (s14-uart-records-carry-pins (cdr records) levels))))
 :hints (("Goal" :use (s14-compulsory-physical-reset-is-the-first-inference-only-record
   (:instance s14-fitted-transmitter-from-powerup-matches-the-decoded-public-uart-service
       (cold (s14-native-cold powerup)) (samples history) (rx 1))
   (:instance s14-m1-uart-trace-selects-known-levels (tx nil)
       (words (s14-native-decoded-response-stream history (s14-public-native-high (s14-native-cold powerup) 0 1))))
   (:instance s14-each-native-record-contains-the-authentic-posted-pin
        (registers (s14-native-cold powerup)) (samples (cons '(0 1) history)) (edge 0) (ghost nil)))
   :in-theory (union-theories '(acl2::stories260k-board-run-from-reset s14-uart-levels-known
      s14-uart-records-carry-pins endp (:e bitp) car-cons cdr-cons) (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
