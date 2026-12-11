(in-package "SV")
(include-book "source-embedding-clock-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-numbered-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-embedding-loop-immediate-is-the-extended-physical-lane
  (equal (svex-eval (s14-operand-expression 'acl2::i) (s03-pre-head-operand-bindings pre))
         (4vec-sign-ext 11 (4vec-concat 10 (s03-head-contact "ii" pre) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-pre-head-operand-bindings s03-measured-paths s03-head-contact
                            (:e s14-operand-expression) (:e s260-operand-sources) (:e s260-operand-paths)
                            svex-eval svex-apply svex-env-lookup)
                           (4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (defthmd s03-the-embedding-lane-fits-the-source-and-issue-encodings
  (implies (unsigned-byte-p 6 lane)
    (and (natp lane) (signed-byte-p 64 lane)
         (equal (4vec-sign-ext 11 (4vec-concat 10 lane 0)) (loghead 64 lane))))
  :hints (("Goal"
           :in-theory (enable signed-byte-p unsigned-byte-p integer-range-p 4vec-concat 4vec-sign-ext
                              4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              acl2::loghead-identity acl2::logext-identity
                              bitops::loghead-of-loghead-2)
           :do-not-induct t))))

(local (defthmd s03-the-numbered-embedding-site-index-is-the-natural-lane
  (implies (natp lane)
    (equal (acl2::tp-index 'acl2::i (acl2::s03-numbered-site-index-environment lane 0 0 0 pos)) lane))
  :hints (("Goal"
           :in-theory (enable acl2::tp-index acl2::tp-get acl2::s03-numbered-site-index-environment
                              pairlis$ assoc-equal)
           :do-not-induct t))))

(defthmd s03-the-observed-embedding-lane-is-the-second-sampled-reference-issue-operand
  (b* ((common (s260-source-configuration))
       (env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (entry (list 1 0 1 2 lane 0 0 0 pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (cadr args) (list :immediate lane))
           (equal (s260-pin-word (nth 1 (s260-port-values (s260-operand-outputs) observed-pre)) 64 t) lane))))
  :hints (("Goal"
           :use ((:instance s03-the-opening-source-clock-releases-its-actual-issue-retirement-and-fetch-ports
                            (pc 1) (age 2) (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (pc 1) (age 2) (i lane) (j 0) (k 0) (ell 0))
                 (:instance s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template
                            (arg 1) (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-embedding-loop-immediate-is-the-extended-physical-lane
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 s03-the-embedding-lane-fits-the-source-and-issue-encodings
                 s03-the-numbered-embedding-site-index-is-the-natural-lane
                 (:instance acl2::s03-equal-reference-coordinates-evaluate-the-same-index-expression
                            (acl2::term 'acl2::i)
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment lane 0 0 0 pos)))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::rom rom) (acl2::sampled sampled) (acl2::arg 1))
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 64) (word lane)))
           :in-theory (set-difference-theories
                        (union-theories '(nth len car-cons cdr-cons (:e nth) (:e len) (:e equal) (:e unsigned-byte-p)
                                          (:e zp) (:e binary-+) (:e natp) (:e posp) (:e consp) (:e integerp) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
