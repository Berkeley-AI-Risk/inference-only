(in-package "ACL2")
(include-book "reference-sampled-preterminal-owner"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-tape-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-ready-reference-sampler-phase-is-non-nil
  (implies (s03-reference-sampler-timing-ready-p s) (tp-get :phase s))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-sampler-timing-ready-p member-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-nonempty-preterminal-reference-prefix-keeps-a-clock-in-reserve
  (implies (and (consp pins) (< (len pins) left))
    (and (< 1 left) (< (len (cdr pins)) (1- left))))
  :hints (("Goal" :in-theory (enable len) :do-not-induct t))))

(defthmd s03-every-released-preterminal-reference-sampler-prefix-keeps-the-tape-seed-generator-and-owner
  (implies (and (s03-reference-sampler-timing-ready-p s)
                (not (tp-get :plan s)) (not (tp-get :tx s))
                (s03-reference-service-prefix-is-released-and-uncancelled-p pins edge rom s)
                (< (len pins) (s03-reference-sampler-clocks-left s))
                (member-equal field '(:tape :cached :seed :rng :owner)))
    (equal (tp-get field (s03-sampled-reference-after-pins pins edge rom s))
           (tp-get field s)))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins pins edge rom s)
           :in-theory (union-theories '(s03-sampled-reference-after-pins
                                        (:induction s03-sampled-reference-after-pins)
                                        s03-reference-service-prefix-is-released-and-uncancelled-p
                                        len atom endp member-equal car-cons cdr-cons (:e endp) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-ready-reference-sampler-phase-is-non-nil
                 s03-a-crossing-clock-with-more-than-one-clock-left-has-not-reached-the-last-row
                 (:instance s03-a-released-nonterminal-reference-pin-advances-the-sampler-timing-one-clock (pins (car pins)))
                 (:instance s03-a-released-reference-sampler-pin-before-completion-keeps-the-owner-and-no-core-or-transmit-work
                            (pins (car pins)))
                 (:instance s03-the-released-preterminal-reference-sampler-preserves-the-command-fields-and-parser-result
                            (pins (car pins)))
                 (:instance s03-nonempty-preterminal-reference-prefix-keeps-a-clock-in-reserve
                            (left (s03-reference-sampler-clocks-left s))))
           :do-not-induct t)))
