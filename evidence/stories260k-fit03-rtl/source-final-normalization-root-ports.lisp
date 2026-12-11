(in-package "SV")
(include-book "source-core-reset-port"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-issue-recipes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-normalization-selected-faults"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s03-final-root-scalar-input-matches-p (age saved radicand)
  (equal (nth 1 (s03-normalization-scalars (equal age 0) saved)) radicand))

(defthmd s03-the-released-final-root-pre-edge-decodes-the-exact-input-gates
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
       (cursor (list 1 0 93 age lane 0 0 0 pos pos)))
    (implies (and (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pins) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (unsigned-byte-p 7 age)
           (equal (s03-head-contact "rst_n" pre) 1)
           (equal (s03-head-contact "pc" pre) 93)
           (equal (s03-head-contact "op" pre) 11)
           (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
           (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
           (equal (s03-measured-paths *s03-core-park-live-paths* pre) '(1 1 0 0))
           (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list age 11))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre)
                  (list 93 age 1)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-core-reset-contact-reads-the-actual-binary-service-pin
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 93 age lane 0 0 0 pos pos)))
                 (:instance stories260k-fit03-the-released-final-normalization-instructions-have-the-exact-issue-and-retirement-contacts
                            (pc 93)))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons
                                        (:e s03-final-normalization-opcode) (:e bitp) (:e member-equal)
                                        (:e equal) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-fitted-radicand-is-unchanged-by-the-signed-recipe-and-engine-width
  (implies (unsigned-byte-p 45 radicand)
    (and (unsigned-byte-p 48 radicand)
         (equal (4vec-concat 45 (s03-normalization-sign-extend-to-issue 48 radicand) 0)
                radicand)))
  :hints (("Goal"
           :in-theory (enable s03-normalization-sign-extend-to-issue
                              unsigned-byte-p signed-byte-p integer-range-p
                              4vec-sign-ext 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::loghead-identity acl2::logext-identity)))))

(defthmd s03-the-final-root-keeps-its-radicand-in-the-match-relation
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 45 radicand)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list 93 age 1))
                  (s03-final-root-scalar-input-matches-p age prior radicand))
      (s03-final-root-scalar-input-matches-p (1+ age) next radicand)))
  :hints (("Goal"
           :use (s03-the-fitted-radicand-is-unchanged-by-the-signed-recipe-and-engine-width
                 (:instance stories260k-fit03-final-normalization-clocks-capture-the-selected-defined-scalar-at-entry-and-hold-it-through-issue
                            (pc 93)))
           :in-theory (union-theories '(s03-final-root-scalar-input-matches-p
                                        unsigned-byte-p integer-range-p member-equal car-cons cdr-cons
                                        (:e expt) (:e <) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-final-root-paths-project-the-radicand-latch-and-first-issue-argument
  (and (equal (nth 0 (s03-measured-paths (s260-operand-outputs) pre)) (s03-head-contact "arg0" pre))
       (equal (nth 1 (list (s03-head-contact "ss_operand" pre) (s03-head-contact "den_operand" pre)
                           (s03-head-contact "a_operand" pre)))
              (s03-head-contact "den_operand" pre)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s03-head-contact (:e s260-operand-outputs) nth)
                           (svex-env-lookup))))))

(defthmd s03-the-actual-final-root-issue-port-carries-the-fitted-radicand
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv & pre &) (s03-work-edge env)))
    (implies (and (unsigned-byte-p 45 radicand) (equal (s03-head-contact "pc" pre) 93)
                  (s03-final-root-scalar-input-matches-p 2 prior radicand))
      (equal (4vec-concat 45 (s03-head-contact "arg0" pre) 0) radicand)))
  :hints (("Goal"
           :use (s03-the-fitted-radicand-is-unchanged-by-the-signed-recipe-and-engine-width
                 s03-the-final-normalization-measured-operands-are-the-actual-saved-latches
                 (:instance s03-the-final-root-paths-project-the-radicand-latch-and-first-issue-argument
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance stories260k-fit03-the-final-square-bias-root-and-gain-recipes-drive-the-actual-issue-arguments
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (union-theories '(s03-final-root-scalar-input-matches-p s03-final-normalization-port-argument-words
                                        nth member-equal car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-final-root-fault-checks-are-quiet-at-every-age-with-the-selected-handshake
  (b* ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (equal (s03-head-contact "op" pre) 11)
                  (equal (s03-head-contact "issue" pre) (if (equal age 2) 1 0))
                  (equal (s03-head-contact "store" pre) (if (equal age 127) 1 0))
                  (implies (equal age 2) (equal (s03-head-contact "root_ready" pre) 1))
                  (implies (equal age 127)
                    (and (equal (s03-head-contact "root_valid" pre) 1)
                         (equal (s03-head-contact "root_fault" pre) 0))))
      (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))))
  :hints (("Goal"
           :use stories260k-fit03-normalization-fault-checks-need-only-the-active-selected-engine-contacts
           :cases ((equal age 2) (equal age 127))
           :in-theory (union-theories '((:e equal) (:e member-equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
