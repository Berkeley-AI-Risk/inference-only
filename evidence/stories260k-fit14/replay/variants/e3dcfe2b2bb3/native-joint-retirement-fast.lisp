; Transfer verified age-two fast inputs to the sampled fast retirement clock.
(in-package "SV")

(include-book "native-reached-short-windows" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-public-preedge" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-intake-transaction-prefix" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-a-fitted-fast-retirement-site-is-in-the-intake-catalog
   (implies (member-equal pc *s14-fast-certified-sites*)
     (member-equal pc *s14-simple-sites*))
   :hints (("Goal"
     :in-theory (union-theories '(member-equal (:e equal) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-real-fast-issue-guard-and-intake-supply-the-original-retirement-value
  (b* ((issue (s14-intake-age-two-state entry r0 r1))
       (retire (s14-native-arithmetic-history (s14-public-native-high issue 1 r2) holds))
       (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
                  (implies (equal (car (s14-progress-decode pc pos)) 2)
                    (s14-reached-short-exp-return-p issue r2))
                  (equal (svex-eval (s14-fast-writeback-data-guard pc)
                                    (s14-public-native-base 1 r2 issue)) 1)
                  (s14-physical-issue-source-domain pc
                    (s14-fast-age-two-payload (s14-public-native-base 1 r2 issue)))
                  (equal (len holds) 4)
                  (s14-reached-arithmetic-interval-p issue (cons r2 (append holds (list rx)))))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre retire 1 rx))
             (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
  :hints (("Goal"
    :use (s14-a-fitted-fast-retirement-site-is-in-the-intake-catalog
          s14-reached-short-sites-contain-the-fast-and-product-classes
          (:instance s14-intake-legal-released-prefix-reaches-the-actual-issue-view
            (prior entry) (rx0 r0) (rx1 r1) (rx2 r2))
          (:instance s14-intake-fifty-fast-sites-supply-the-reached-writeback-operand-premise
            (prior entry) (rx0 r0) (rx1 r1) (rx2 r2))
          (:instance s14-reached-short-slot-derives-issue-interior-and-retire-controls
            (prior (s14-intake-age-two-state entry r0 r1)) (issue-rx r2) (retire-rx rx))
          (:instance s14-fast-sites-retire-the-original-word-from-the-sampled-writeback-guard
            (issue-prior (s14-intake-age-two-state entry r0 r1)) (issue-rx r2)
            (hold-rx holds) (retire-rx rx) (locals (s14-entry-locals i j k ell pos))))
    :in-theory (union-theories '(s14-intake-transaction-prefix-p s14-reached-short-cursor-state-p
          s14-public-native-pre s14-native-observed-rise
          mv-nth (:e mv-nth) (:e zp) (:e binary-+) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
