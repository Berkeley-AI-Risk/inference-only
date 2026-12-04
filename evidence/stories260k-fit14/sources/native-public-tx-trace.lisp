(in-package "SV")
(include-book "native-public-tx-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-tx-prior" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-public-uart-reset-pin" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(defun s14-native-uart-pin-history (samples prior)
 (if (endp samples) nil
  (b* ((rst (caar samples)) (rx (cadar samples)) (high (s14-public-native-high prior rst rx)))
   (cons (svex-env-lookup "uart_tx" (s14-public-native-post prior rst rx))
         (s14-native-uart-pin-history (cdr samples) high)))))
(defun s14-native-authenticated-replies (samples prior)
 (if (endp samples) nil
  (b* ((rst (caar samples)) (rx (cadar samples)) (high (s14-public-native-high prior rst rx)))
   (cons (s14-fitted-uart-word (s14-public-native-base rst rx prior))
         (s14-native-authenticated-replies (cdr samples) high)))))
(defun s14-native-uart-control-history-known (samples prior)
 (if (endp samples) t
  (b* ((rst (caar samples)) (rx (cadar samples)) (high (s14-public-native-high prior rst rx)))
   (and (bitp rst) (bitp rx) (s14-fitted-owner-inputs-known prior rst rx)
        (s14-mode-valid (s14-fitted-owner-prior-mode prior rst rx))
        (s14-native-uart-control-history-known (cdr samples) high)))))
(defun s14-native-uart-trace-induct (samples prior ghost)
 (if (endp samples) (list prior ghost)
  (b* ((rst (caar samples)) (rx (cadar samples)) (base (s14-public-native-base rst rx prior))
       (g (s14-uart-ghost-next (s14-fitted-transmitter-view prior) ghost (s14-fitted-uart-word base))))
   (s14-native-uart-trace-induct (cdr samples) (s14-public-native-high prior rst rx) g))))
(defthmd s14-native-physical-uart-levels-match-every-clock-in-the-m1-response-history
 (implies (and (s14-ghost-agrees (s14-fitted-transmitter-view prior) ghost)
               (s14-native-uart-control-history-known samples prior))
  (equal (s14-native-uart-pin-history samples prior)
         (s14-uart-reference-trace (s14-ghost-view ghost) (s14-native-authenticated-replies samples prior))))
 :hints (("Goal" :induct (s14-native-uart-trace-induct samples prior ghost)
   :in-theory (union-theories '(s14-native-uart-trace-induct) (theory 'minimal-theory)))
  ("Subgoal *1/1" :in-theory (union-theories '(s14-native-uart-pin-history s14-native-authenticated-replies
                                    s14-uart-reference-trace) (theory 'minimal-theory)))
  ("Subgoal *1/2" :use ((:instance s14-actual-native-serial-pin-and-phase-refine-m1-on-each-clock
                   (rst (caar samples)) (rx (cadar samples)))
    (:instance s14-fitted-transmitter-goes-through-original-uart-history-transition (rst (caar samples)) (rx (cadar samples))))
   :in-theory (union-theories '(s14-native-uart-pin-history s14-native-authenticated-replies
       s14-native-uart-control-history-known s14-transmitter-view-depends-only-on-prior-native-registers
       s14-uart-reference-trace ifix car-cons cdr-cons (:e endp) (:e atom)) (theory 'minimal-theory))
       :do-not '(preprocess) :do-not-induct t)))
(defthmd s14-native-uart-pin-history-from-an-arbitrary-compulsory-reset
 (b* ((first (s14-public-native-high cold 0 rx)))
  (implies (and (bitp rx) (s14-native-uart-control-history-known samples first))
    (equal (s14-native-uart-pin-history samples first)
           (s14-uart-reference-trace nil (s14-native-authenticated-replies samples first)))))
 :hints (("Goal" :use ((:instance s14-native-uart-ghost-is-empty-after-arbitrary-powerup-reset (prior cold))
     (:instance s14-native-physical-uart-levels-match-every-clock-in-the-m1-response-history
       (ghost nil) (prior (s14-public-native-high cold 0 rx))))
   :in-theory (union-theories '((:e s14-ghost-view)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-first-reset-and-every-subsequent-postedge-match-the-m1-uart
 (b* ((first (s14-public-native-high cold 0 rx)))
  (implies (and (bitp rx) (s14-native-uart-control-history-known samples first))
    (equal (s14-native-uart-pin-history (cons (list 0 rx) samples) cold)
          (cons 1 (s14-uart-reference-trace nil (s14-native-authenticated-replies samples first))))))
 :hints (("Goal" :use (s14-native-uart-pin-history-from-an-arbitrary-compulsory-reset
         (:instance s14-native-uart-wire-idles-on-every-compulsory-reset (prior cold)))
    :expand ((s14-native-uart-pin-history (cons (list 0 rx) samples) cold))
    :in-theory (union-theories '(endp car-cons cdr-cons) (theory 'minimal-theory)) :do-not-induct t)))
