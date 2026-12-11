(in-package "SV")
(include-book "source-pre-head-scalar-banks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-opening-token-register-and-latch-are-the-first-observed-scalar-words
  (and (equal (car (s03-measured-paths (s03-scalar-contacts t) sample)) (s03-head-contact "token_q" sample))
       (equal (car (s03-measured-paths (s03-scalar-contacts nil) sample))
              (s03-head-contact "token_operand" sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-the-measured-token-and-embedding-operand-are-the-actual-saved-scalar-words
  (b* (((mv next pre post) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (and (equal (s03-head-contact "token_q" pre) (car (s03-saved-scalar-words t prior)))
         (equal (s03-head-contact "token_operand" pre) (car (s03-saved-scalar-words nil prior)))
         (equal (s03-head-contact "token_q" post) (car (s03-saved-scalar-words t next)))
         (equal (s03-head-contact "token_operand" post) (car (s03-saved-scalar-words nil next)))))
  :hints (("Goal"
           :use ((:instance s03-the-opening-token-register-and-latch-are-the-first-observed-scalar-words
                            (sample (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-opening-token-register-and-latch-are-the-first-observed-scalar-words
                            (sample (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil)))
           :in-theory (union-theories '((:e booleanp)) (theory 'minimal-theory)))))

(local (defthmd s03-the-token-scalar-cut-binds-the-measured-opening-ports
  (let ((stores (s03-scalar-port-environment t pre))
        (latches (s03-scalar-port-environment nil pre)))
    (and (equal (svex-env-lookup "result" stores) (s03-head-contact "result" pre))
         (equal (svex-env-lookup "token_fetch" latches) (s03-head-contact "token_fetch" pre))
         (equal (svex-env-lookup "token_q" latches) (s03-head-contact "token_q" pre))
         (equal (svex-env-lookup "token_operand" latches) (s03-head-contact "token_operand" pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-decoded-pc-zero-retirement-selects-the-low-ten-result-bits
  (equal (car (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth 0 *s14-pc-insns*)) 1) words))
         (4vec-concat 10 (svex-env-lookup "result" words) 0))
  :hints (("Goal" :in-theory (enable (:e s14-scalar-write-spec) svexlist-eval svex-eval svex-apply)))))

(local (defthmd s03-the-embedding-token-latch-captures-or-holds-according-to-its-exact-enable
  (implies (bitp (svex-env-lookup "token_fetch" words))
    (equal (car (svexlist-eval (s03-scalar-source-expressions nil) words))
           (4vec-concat 10 (if (equal (svex-env-lookup "token_fetch" words) 1)
                                (svex-env-lookup "token_q" words) (svex-env-lookup "token_operand" words)) 0)))
  :hints (("Goal" :cases ((equal (svex-env-lookup "token_fetch" words) 1))
           :in-theory (enable (:e s03-scalar-source-expressions) bitp svexlist-eval svex-eval svex-apply
                              4vec-?* 3vec-?*)))))

(local (defthmd s03-a-defined-ten-bit-token-is-unchanged-by-the-physical-register-crop
  (implies (unsigned-byte-p 10 token) (equal (4vec-concat 10 token 0) token))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                                    bitops::loghead-identity)))))

(defthm stories260k-fit03-the-retiring-physical-tape-copy-saves-the-token-for-the-embedding-loop
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (word (s03-head-contact "result" pre)))
    (implies (and (equal (s03-head-contact "pc" pre) 0) (equal (s03-head-contact "store" pre) 1)
                  (unsigned-byte-p 10 word))
      (equal (car (s03-saved-scalar-words t next)) word)))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 (:instance s03-the-token-scalar-cut-binds-the-measured-opening-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-decoded-pc-zero-retirement-selects-the-low-ten-result-bits
                            (words (s03-scalar-port-environment t
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact (:e svar) (:e natp) (:e <) (:e bitp)
                                        s03-a-defined-ten-bit-token-is-unchanged-by-the-physical-register-crop)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-actual-embedding-token-fetch-latches-the-retired-token-and-later-clocks-hold-it
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (enable (s03-head-contact "token_fetch" pre))
       (word (if (equal enable 1) (car (s03-saved-scalar-words t prior))
               (car (s03-saved-scalar-words nil prior)))))
    (implies (and (bitp enable) (unsigned-byte-p 10 word))
      (equal (car (s03-saved-scalar-words nil next)) word)))
  :hints (("Goal"
           :use (s03-the-measured-token-and-embedding-operand-are-the-actual-saved-scalar-words
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance s03-the-token-scalar-cut-binds-the-measured-opening-ports
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-embedding-token-latch-captures-or-holds-according-to-its-exact-enable
                            (words (s03-scalar-port-environment nil
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '((:e booleanp)
                                        s03-a-defined-ten-bit-token-is-unchanged-by-the-physical-register-crop)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
