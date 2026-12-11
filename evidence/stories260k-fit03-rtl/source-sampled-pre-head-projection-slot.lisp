(in-package "SV")
(include-book "source-pre-head-projection-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-trained-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-projection-site-selects-a-static-mac-template-with-a-trained-word
  (implies (s03-pre-head-projection-site-p pc)
    (and (natp pc) (< pc 98) (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
         (equal (car (nth pc *s14-pc-insns*)) :mac)))
  :hints (("Goal" :in-theory (enable s03-pre-head-projection-site-p)))))

(local (defthmd s03-the-one-indexed-argument-is-the-second-word
  (equal (nth 1 arguments) (cadr arguments))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-sampled-mac-transaction-value-is-its-declared-accumulator-plus-the-product
  (b* ((tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx)))
    (implies (equal (caar (acl2::s03-sampled-decoded-instruction sampled)) :mac)
      (equal (cadddr tx) (+ (cadr (nth 0 args)) (* (cadr (nth 1 args)) (cadr (nth 2 args)))))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction acl2::tp-value
                                        s03-the-one-indexed-argument-is-the-second-word
                                        nth car-cons cdr-cons (:e zp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-middle-projection-issue-word-is-the-measured-coefficient-slot
  (equal (nth 1 (s03-measured-paths (s260-operand-outputs) pre)) (s03-head-contact "arg1" pre))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                                  (svex-env-lookup))))))

(defthm stories260k-fit03-a-released-trained-projection-retires-its-exact-sampled-reference-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (held (s03-service-state-after-pins work-pins waited common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-pre-head-projection-site-p pc)
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry) (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (consp work-pins) (equal (len work-pins) 5)
                  (s03-released-uncancelled-core-pin-prefix-p work-pins waited common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) (loghead 64 (cadddr tx))))))
  :hints (("Goal"
           :use (s03-a-projection-site-selects-a-static-mac-template-with-a-trained-word
                 (:instance s03-the-two-released-intake-clocks-leave-the-original-transaction-ready-to-issue
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-the-sampled-mac-transaction-value-is-its-declared-accumulator-plus-the-product
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-released-projection-issue-uses-its-sampled-accumulator-and-activation
                            (issue-pin (car work-pins)))
                 (:instance stories260k-fit03-the-released-trained-weight-read-and-issue-carry-the-exact-reference-coefficient
                            (issue-pin (car work-pins)))
                 (:instance s03-the-middle-projection-issue-word-is-the-measured-coefficient-slot
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                    (car work-pins) (s260-source-configuration))))))
                 (:instance s03-the-five-released-projection-work-clocks-carry-the-matched-arguments-to-retirement
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))
                            (accumulator (cadr (nth 0 (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))
                            (weight (cadr (nth 1 (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))
                            (activation (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))))
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        s03-trained-projection-issue-operands-match-p
                                        s03-released-uncancelled-core-pin-prefix-p
                                        endp car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
