(in-package "SV")
(include-book "source-sampled-pre-head-scalar-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-two-exponential-sites-read-the-first-sixty-four-bit-accumulator-source
  (implies (member-equal pc '(48 76))
    (let ((args (cddr (nth pc *s14-pc-insns*))))
      (and (equal args '((:a))) (< 0 (len args))
           (s14-uses-bank args :a) (s03-scalar-bank-row :a)
           (equal (nth 4 (s03-scalar-bank-row :a)) 64)
           (natp pc) (< pc 98))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal (:e s14-uses-bank) (:e s03-scalar-bank-row)
                                        (:e nth) (:e car) (:e cdr) (:e equal) (:e natp) (:e len) (:e <))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-exponential-index-input-is-the-first-numbered-measured-contact
  (equal (nth 0 (s03-measured-paths (s260-operand-outputs) sample)) (s03-head-contact "arg0" sample))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(local (defthmd s03-the-first-exponential-argument-list-entry-is-argument-zero
  (equal (nth 0 args) (car args))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-a-sampled-exponential-site-has-a-signed-and-marked-accumulator
  (b* ((rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (word (acl2::tp-read '(:a) (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (acl2::s03-scratch-state-ready-p sampled marks))
      (and (acl2::s14-word-defined '(:a) marks) (signed-byte-p 64 word)
           (equal (cadar (cadr tx)) word))))
  :hints (("Goal"
           :use (s03-the-two-exponential-sites-read-the-first-sixty-four-bit-accumulator-source
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
                            (age 0) (arg 0) (bank :a) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes (age 0))
                 (:instance s03-a-sampled-reference-scalar-argument-of-a-fitting-transaction-is-within-its-physical-width
                            (arg 0) (bank :a)
                            (transaction (acl2::s03-sampled-decoded-transaction
                                           (acl2::stories260k-fixed-rom) sampled))))
           :in-theory (union-theories '(s03-the-first-exponential-argument-list-entry-is-argument-zero
                                        member-equal car-cons cdr-cons
                                        (:e natp) (:e nth) (:e zp) (:e <) (:e equal) (:e len))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & request &) (s03-work-edge (s03-source-edge-environment fetched request-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (requested (list 1 0 pc 1 i j k ell pos limit))
       (word (cadar (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0))
      (and (signed-byte-p 64 word) (unsigned-byte-p 64 (s03-head-contact "arg0" request))
           (equal (s03-head-contact "arg0" request) (loghead 64 word))
           (equal (s03-head-contact "rst_n" request) 1)
           (s14-progress-domain requested) (equal (s03-pre-head-saved-cursor fetched) requested))))
  :hints (("Goal"
           :use (s03-the-two-exponential-sites-read-the-first-sixty-four-bit-accumulator-source
                 s03-a-sampled-exponential-site-has-a-signed-and-marked-accumulator
                 (:instance stories260k-fit03-a-released-scalar-fetch-latches-the-exact-marked-reference-word
                            (bank :a) (pin fetch-pin) (common (s260-source-configuration))
                            (ram (acl2::tp-get :ram sampled)))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 1) (pin request-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-a-named-scalar-issue-word-encodes-the-fitted-signed-reference-value-in-its-latch
                            (arg 0) (pin request-pin) (common (s260-source-configuration))
                            (word (acl2::tp-read '(:a) (acl2::tp-get :ram sampled) nil nil))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-the-exponential-index-input-is-the-first-numbered-measured-contact
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                       request-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons
                                          bitops::unsigned-byte-p-of-loghead member-equal (:e nth)
                                          (:e nfix) (:e binary-+) (:e zp) (:e equal) (:e <) (:e natp) (:e integerp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
