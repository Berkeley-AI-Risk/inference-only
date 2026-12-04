(in-package "SV")

(include-book "native-fast-rotary-ready" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scalar-state" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-issue-b-input-is-the-selected-register-projection
   (equal (svex-eval (s14-public-limit-term 64 (svex-var key)) env)
          (4vec-concat 64 (svex-env-lookup key env) 0))
   :hints (("Goal" :in-theory (enable s14-public-limit-term svex-eval svexlist-eval
                                     svex-apply svex-kind svex-quote->val)))))

(local
 (defthmd s14-issue-b-pin-lookup
   (equal (svex-env-lookup key (cons (cons pin value) rest))
          (if (equal (svar-fix key) pin) (4vec-fix value) (svex-env-lookup key rest)))
   :hints (("Goal" :in-theory (enable svex-env-lookup)))))

(local
 (defthmd s14-issue-b-key-is-independent-of-the-two-sampled-pins
   (equal (svex-env-lookup (s14-public-register-key '("core" . "b_q"))
                          (s14-public-native-base rst rx prior))
          (svex-env-lookup (s14-public-register-key '("core" . "b_q")) prior))
   :hints (("Goal"
     :in-theory (union-theories '(s14-public-native-base s14-public-base-env
           svex-env-lookup-of-append s14-issue-b-pin-lookup
           (:e s14-public-register-key) (:e svar-fix) (:e svex-env-boundp)
           (:e s14-machine-tables) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not-induct t))))

(defthmd s14-issue-b-capture-input-is-the-actual-scalar-b-q
  (equal (svex-eval (s14-B-issue-input t) (s14-public-native-base rst rx prior))
         (s14-scalar-actual-word :b nil prior))
  :hints (("Goal"
    :use (s14-issue-b-key-is-independent-of-the-two-sampled-pins
          (:instance s14-issue-b-input-is-the-selected-register-projection
            (key (s14-public-register-key '("core" . "b_q")))
            (env (s14-public-native-base rst rx prior))))
    :in-theory (union-theories '(s14-B-issue-input s14-public-previous-term
          s14-issue-b-key-is-independent-of-the-two-sampled-pins
          s14-scalar-actual-word s14-scalar-native-part
          (:e assoc-equal) (:e s14-scalar-native-lane) (:e s14-public-register-key)
          (:e equal) (:e len) (:e nth) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not-induct t)))

(defun s14-issue-selected-b-q-history-p (prior pins)
  (declare (xargs :measure (acl2-count pins)))
  (if (endp pins) t
    (b* ((rst (caar pins)) (rx (cadar pins))
         (ce (svex-eval (s14-B-fetch-enable) (s14-public-native-base rst rx prior))))
      (and (s14-issue-selected-b-q-history-p (s14-public-native-high prior rst rx) (cdr pins))
           (bitp rst) (bitp rx) (bitp ce)
           (implies (equal ce 1) (integerp (s14-scalar-actual-word :b nil prior)))))))

(defthmd s14-actual-b-fetch-history-needs-only-the-selected-scalar-word
  (implies (s14-issue-selected-b-q-history-p prior pins)
           (s14-B-selected-fetch-history-p prior pins))
  :hints (("Goal" :induct (s14-issue-selected-b-q-history-p prior pins)
    :in-theory (union-theories '(s14-issue-selected-b-q-history-p
          s14-B-selected-fetch-history-p s14-issue-b-capture-input-is-the-actual-scalar-b-q
          endp (:e endp) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(defthmd s14-fit14-selected-scalar-b-q-keeps-the-real-issue-b-known
  (let ((prior (s14-native-cold powerup)))
    (implies (s14-issue-selected-b-q-history-p prior pins)
      (integerp (svex-eval (s14-arithmetic-source-word "b")
                           (s14-public-native-base 1 rx (s14-B-history-actual-state prior pins))))))
  :hints (("Goal"
    :use ((:instance s14-B-cold-and-selected-storage-fetches-establish-the-retained-word
             (reset-rx pins) (issue-rx rx))
           (:instance s14-actual-b-fetch-history-needs-only-the-selected-scalar-word
             (prior (s14-native-cold powerup))) )
    :in-theory (theory 'minimal-theory)
    :do-not-induct t)))
