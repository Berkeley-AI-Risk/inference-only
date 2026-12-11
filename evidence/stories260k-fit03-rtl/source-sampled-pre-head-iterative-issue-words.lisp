(in-package "SV")
(include-book "source-sampled-pre-head-iterative-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-iterative-operand-words (transaction)
  (let* ((args (cadr transaction))
         (first (cadar args)))
    (if (equal (car transaction) :isqrt) (list first 0)
      (list (loghead 64 first) (cadadr args)))))

(local (defthmd s03-the-numbered-iterative-arguments-read-the-first-two-measured-contacts
  (let ((words (s03-measured-paths (s260-operand-outputs) pre)))
    (and (equal (nth 0 words) (s03-head-contact "arg0" pre))
         (equal (nth 1 words) (s03-head-contact "arg1" pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(local (defthmd s03-a-positive-64-bit-signed-reference-divisor-is-an-unchanged-unsigned-word
  (implies (and (posp d) (signed-byte-p 64 d))
    (and (unsigned-byte-p 64 d) (equal (loghead 64 d) d)))
  :hints (("Goal"
           :in-theory (enable acl2::loghead-identity unsigned-byte-p signed-byte-p integer-range-p)))))

(local (defthmd s03-slicing-a-defined-encoded-operand-reads-its-low-bits
  (implies (and (natp width) (<= width 64))
    (equal (4vec-concat width (loghead 64 word) 0) (loghead width word)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2)))))

(local (defthmd s03-the-encoded-root-operand-preserves-the-sampled-45-bit-radicand
  (implies (unsigned-byte-p 45 rad)
    (equal (4vec-concat 45 (loghead 64 rad) 0) rad))
  :hints (("Goal"
           :use ((:instance s03-slicing-a-defined-encoded-operand-reads-its-low-bits
                            (width 45) (word rad)))
           :in-theory (enable acl2::loghead-identity)))))

(local (defthmd s03-the-first-two-numbered-issue-arguments-project-by-car-and-cadr
  (and (equal (nth 0 args) (car args)) (equal (nth 1 args) (cadr args)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-the-actual-iterative-issue-receives-both-defined-sampled-input-words
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (op (car tx))
       (words (s03-sampled-iterative-operand-words tx)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (member-equal op '(:isqrt :div))
                  (if (equal op :isqrt) (unsigned-byte-p 45 (cadar (cadr tx)))
                    (posp (cadadr (cadr tx))))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (if (equal op :isqrt)
          (and (unsigned-byte-p 45 (car words))
               (equal (4vec-concat 45 (s03-head-contact "arg0" issue) 0) (car words)))
        (and (unsigned-byte-p 64 (car words)) (unsigned-byte-p 64 (cadr words))
             (not (equal (cadr words) 0))
             (equal (4vec-concat 64 (s03-head-contact "arg0" issue) 0) (car words))
             (equal (4vec-concat 64 (s03-head-contact "arg1" issue) 0) (cadr words))))))
  :hints (("Goal"
           :use ((:instance s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand (arg 0))
                 (:instance s03-a-required-iterative-issue-word-encodes-the-exact-sampled-reference-operand (arg 1))
                 (:instance s03-the-numbered-iterative-arguments-read-the-first-two-measured-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin
                                                                                         (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                   issue-pin (s260-source-configuration))))))
                 (:instance s03-the-encoded-root-operand-preserves-the-sampled-45-bit-radicand
                            (rad (cadar (cadr (acl2::s03-sampled-decoded-transaction
                                               (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-a-positive-64-bit-signed-reference-divisor-is-an-unchanged-unsigned-word
                            (d (cadadr (cadr (acl2::s03-sampled-decoded-transaction
                                               (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-slicing-a-defined-encoded-operand-reads-its-low-bits
                            (width 64)
                            (word (cadar (cadr (acl2::s03-sampled-decoded-transaction
                                                (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance s03-slicing-a-defined-encoded-operand-reads-its-low-bits
                            (width 64)
                            (word (cadadr (cadr (acl2::s03-sampled-decoded-transaction
                                                 (acl2::stories260k-fixed-rom) sampled))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-iterative-operand-words s03-signed-issue-word-agrees-p
                                          s03-iterative-issue-argument-count member-equal posp
                                          s03-the-first-two-numbered-issue-arguments-project-by-car-and-cadr
                                          bitops::unsigned-byte-p-of-loghead car-cons cdr-cons
                                          (:e equal) (:e <) (:e natp) (:e nfix) (:e integerp))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
