(in-package "SV")
(include-book "source-sampled-pre-head-scratch-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-output-hold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-an-ordinary-fetch-bank-selects-a-listed-array-and-encodes-a-word-of-its-width
  (let* ((row (s03-ordinary-reference-bank-row bank))
         (width (cadr row)))
    (implies row
      (and (member-equal row *s260-local-arrays*)
           (unsigned-byte-p width (loghead width word)))))
  :hints (("Goal"
           :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal
                              bitops::unsigned-byte-p-of-loghead)))))

(defthm stories260k-fit03-two-released-intake-clocks-deliver-each-requested-sampled-scratch-operand-to-issue
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited waiting &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (ready (list 1 0 pc 2 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (ram (acl2::tp-get :ram sampled))
       (row (s03-ordinary-reference-bank-row bank))
       (output (s260-array-q-key (car row))))
    (implies (and row (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" waiting) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks))
      (and (equal (s03-pre-head-saved-cursor waited) ready) (s14-progress-domain ready)
           (equal (s03-head-contact "pc" issue) pc) (equal (s03-head-contact "issue" issue) 1)
           (equal (svex-env-lookup output issue) (loghead (cadr row) (acl2::tp-read key ram nil nil))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 0) (pin fetch-pin))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 1) (pin wait-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (pin issue-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
                                      wait-pin common)))))
                 (:instance stories260k-fit03-released-intake-reads-every-ordinary-operand-requested-by-the-decoded-sampled-instruction
                            (pin fetch-pin))
                 (:instance s03-an-ordinary-fetch-bank-selects-a-listed-array-and-encodes-a-word-of-its-width
                            (word (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil)))
                 (:instance s03-the-output-is-the-same-saved-contact-after-one-edge-and-before-the-next
                            (row (s03-ordinary-reference-bank-row bank)) (pin fetch-pin) (following-pin wait-pin))
                 (:instance stories260k-fit03-the-released-pre-head-wait-clock-carries-every-defined-ordinary-fetch-word-to-issue
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p (:e member-equal) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
