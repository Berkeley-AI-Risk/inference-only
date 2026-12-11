(in-package "SV")
(include-book "source-sampled-pre-head-scalar-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-scalar-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-issue-recipe"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-fetched-named-scalar-and-cursor-are-ready-after-the-wait-clock
  (b* (((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (issue (list 1 0 pc 2 i j k ell pos limit))
       (row (s03-scalar-bank-row bank))
       (word (acl2::tp-read (list bank) ram nil nil)))
    (implies (and row (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (natp pc) (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (s14-uses-bank (cddr (nth pc *s14-pc-insns*)) bank)
                  (acl2::s14-word-defined (list bank) marks)
                  (s03-all-marked-scalars-agree-p prior ram marks))
      (and (s14-progress-domain issue) (equal (s03-pre-head-saved-cursor waited) issue)
           (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil waited))
                  (loghead (nth 4 row) word)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-released-scalar-fetch-latches-the-exact-marked-reference-word
                            (pin fetch-pin))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (pin fetch-pin) (age 0))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pin wait-pin) (age 1))
                 (:instance stories260k-fit03-after-intake-a-released-pre-head-clock-holds-the-latched-scalar-word
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin common))))
                            (pin wait-pin) (age 1) (word (acl2::tp-read (list bank) ram nil nil))))
           :in-theory (union-theories '(member-equal (:e equal) (:e binary-+)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-pre-head-issue-clock-encodes-the-saved-named-scalar
  (b* (((mv & issue &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (bank (car (nth arg operands)))
       (row (s03-scalar-bank-row bank))
       (width (nth 4 row)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (natp arg) (< arg 4) (< arg (len operands)) row (signed-byte-p width word)
                  (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil prior))
                         (loghead width word)))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2))
                 s03-a-named-scalar-issue-word-encodes-the-fitted-signed-reference-value-in-its-latch)
           :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-numbered-source-scalar-words-fit-sixty-four-bits
  (implies (and (s03-scalar-bank-row bank)
                (signed-byte-p (nth 4 (s03-scalar-bank-row bank)) word))
    (signed-byte-p 64 word))
  :hints (("Goal" :in-theory (enable s03-scalar-bank-row assoc-equal)))))

(defthm stories260k-fit03-the-numbered-sampled-scalar-argument-is-the-physical-issued-value
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (bank (car template))
       (ram (acl2::tp-get :ram sampled))
       (word (acl2::tp-read (list bank) ram nil nil))
       (argument (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior ram marks)
                  (natp arg) (< arg 4) (< arg (len operands))
                  (s03-scalar-bank-row bank) (equal template (list bank))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (equal argument (list (list bank) word))
           (signed-byte-p 64 word)
           (equal (nth arg (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word)))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
                            (age 0) (rom (acl2::stories260k-fixed-rom))
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
                 (:instance s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes (age 0))
                 (:instance s03-a-sampled-reference-scalar-argument-of-a-fitting-transaction-is-within-its-physical-width
                            (transaction (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
                 (:instance s03-the-fetched-named-scalar-and-cursor-are-ready-after-the-wait-clock
                            (common (s260-source-configuration))
                            (ram (acl2::tp-get :ram sampled))
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
                 (:instance s03-the-pre-head-issue-clock-encodes-the-saved-named-scalar
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                        prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))
                            (pin issue-pin) (common (s260-source-configuration))
                            (word (acl2::tp-read (list (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                                                 (acl2::tp-get :ram sampled) nil nil)))
                 (:instance s03-the-numbered-source-scalar-words-fit-sixty-four-bits
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                            (word (acl2::tp-read (list (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                                                 (acl2::tp-get :ram sampled) nil nil))))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
