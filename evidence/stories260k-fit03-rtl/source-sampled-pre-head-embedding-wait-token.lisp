(in-package "SV")
(include-book "source-sampled-pre-head-embedding-reference-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-clock-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-token-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-first-embedding-argument-is-the-marked-token
  (and (equal (cddr (nth 1 *s14-pc-insns*)) '((:token) acl2::i))
       (s14-uses-bank (cddr (nth 1 *s14-pc-insns*)) :token)
       (s03-scalar-bank-row :token)
       (equal (nth 4 (s03-scalar-bank-row :token)) 10))
  :hints (("Goal"
           :in-theory (union-theories '((:e nth) (:e s14-uses-bank) (:e s03-scalar-bank-row) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-projecting-the-first-scalar-word-selects-the-token
  (and (equal (s03-selected-scalar-word :token words) (car words))
       (equal (nth 0 words) (car words)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-selected-scalar-word nth
                                        (:e position-equal) (:e strip-cars) (:e equal) (:e zp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-six-bit-embedding-lane-is-natural
  (implies (unsigned-byte-p 6 lane) (natp lane))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-an-unsigned-nine-bit-reference-token-fills-the-ten-bit-operand-exactly
  (implies (unsigned-byte-p 9 token)
    (equal (loghead 10 token) token))
  :hints (("Goal" :in-theory (enable acl2::loghead-identity unsigned-byte-p integer-range-p)))))

(local (defthmd s03-the-sampled-memory-invariant-provides-the-embedding-readiness-facts
  (implies (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
    (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
         (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
         (acl2::s03-scratch-state-ready-p sampled marks)))
  :hints (("Goal" :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p)
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-decoded-embedding-uses-the-first-token-scalar
  (implies (equal (car (acl2::s03-sampled-decoded-instruction sampled)) (nth 1 *s14-pc-insns*))
    (and (equal (nth 0 (cddar (acl2::s03-sampled-decoded-instruction sampled))) '(:token))
         (< 0 (len (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
  :hints (("Goal" :in-theory (union-theories '(nth car-cons cdr-cons (:e nth) (:e len) (:e <) (:e zp))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-at-embedding-fetch-the-first-reference-word-is-the-marked-token-bank
  (b* ((rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)))
      (and (acl2::s14-word-defined '(:token) marks)
           (equal (car args) (list '(:token) (acl2::tp-read '(:token) (acl2::tp-get :ram sampled) nil nil))))))
  :hints (("Goal"
           :use (s03-the-first-embedding-argument-is-the-marked-token
                 (:instance s03-the-sampled-memory-invariant-provides-the-embedding-readiness-facts
                            (rom (acl2::stories260k-fixed-rom)))
                 s03-the-decoded-embedding-uses-the-first-token-scalar
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
                            (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0) (bank :token) (arg 0)
                            (rom (acl2::stories260k-fixed-rom))))
           :in-theory (union-theories '(nth (:e nth) (:e equal) (:e natp) (:e zp) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-embedding-fetch-matches-both-wait-states
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched pre &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (cursor (list 1 0 1 1 lane 0 0 0 pos limit)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor fetched) cursor)
           (unsigned-byte-p 6 lane) (natp lane)
           (s03-sampled-pre-head-memory-matches-p fetched rom sampled-next greedy-next tail (car cache) (cadr cache) marks)
           (equal (acl2::tp-get :plan sampled-next) (acl2::tp-get :plan sampled))
           (equal (acl2::tp-get :tape sampled-next) (acl2::tp-get :tape sampled))
           (equal (acl2::s03-sampled-decoded-transaction rom sampled-next)
                  (acl2::s03-sampled-decoded-transaction rom sampled)))))
  :hints (("Goal"
           :use (s03-a-six-bit-embedding-lane-is-natural
                 (:instance s03-the-sampled-memory-invariant-provides-the-embedding-readiness-facts
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance stories260k-fit03-every-released-fetch-or-wait-clock-preserves-sampled-memory-and-advances-to-the-next-age
                            (pin fetch-pin) (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0)
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (age 0) (pc 1) (pins fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                            (age 0) (pc 1) (i lane) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance acl2::s03-before-retirement-a-sampled-clock-keeps-the-same-decoded-instruction-operands-and-marks
                            (acl2::engine sampled) (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::marks marks)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-embedding-cursor-successor cons-equal car-cons cdr-cons
                                          (:e member-equal) (:e unsigned-byte-p) (:e natp) (:e zp)
                                          (:e equal) (:e <) (:e binary-+))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-marked-embedding-fetch-measures-the-word-in-the-physical-wait-latch
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (word (acl2::tp-read '(:token) ram nil nil)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (acl2::s14-word-defined '(:token) marks)
                  (s03-all-marked-scalars-agree-p prior ram marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0))
      (equal (s03-head-contact "token_operand" wait) (loghead 10 word))))
  :hints (("Goal"
           :use (s03-the-first-embedding-argument-is-the-marked-token
                 (:instance stories260k-fit03-a-released-scalar-fetch-latches-the-exact-marked-reference-word
                            (pin fetch-pin) (pc 1) (i lane) (j 0) (k 0) (ell 0) (bank :token)
                            (common (s260-source-configuration)))
                 (:instance s03-the-measured-token-and-embedding-operand-are-the-actual-saved-scalar-words
                            (pins wait-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-projecting-the-first-scalar-word-selects-the-token
                                          (:e nth) (:e natp) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-embedding-wait-clock-uses-the-fetched-reference-token
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (entry (list 1 0 1 0 lane 0 0 0 pos limit))
       (cursor (list 1 0 1 1 lane 0 0 0 pos limit))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       (token (ifix (nth pos (acl2::tp-get :tape sampled-next)))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pos)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0))
      (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor fetched) cursor)
           (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
           (equal (s03-head-contact "token_operand" wait) token))))
  :hints (("Goal"
           :use (s03-the-released-embedding-fetch-matches-both-wait-states
                 s03-at-embedding-fetch-the-first-reference-word-is-the-marked-token-bank
                 (:instance s03-a-marked-embedding-fetch-measures-the-word-in-the-physical-wait-latch
                            (ram (acl2::tp-get :ram sampled)))
                 (:instance s03-the-sampled-reference-embedding-wait-clock-reads-the-coefficient-for-the-exact-tape-token
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                              prior fetch-pin (s260-source-configuration)))))
                            (sampled (mv-nth 0 (acl2::ts-core-clock (acl2::stories260k-fixed-rom) sampled)))
                            (greedy (mv-nth 0 (acl2::tp-engine (acl2::stories260k-fixed-rom) greedy)))
                            (i lane)
                            (shadow (car (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty)))
                            (dirty (cadr (acl2::m5d-cache-shadow-step (acl2::stories260k-fixed-rom) greedy shadow dirty))))
                 (:instance s03-an-unsigned-nine-bit-reference-token-fills-the-ten-bit-operand-exactly
                            (token (ifix (nth pos (acl2::tp-get :tape sampled))))))
           :in-theory (set-difference-theories
                        (union-theories '(cons-equal car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
