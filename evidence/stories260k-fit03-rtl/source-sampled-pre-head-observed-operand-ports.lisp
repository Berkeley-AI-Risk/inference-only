(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-ordinary-issue-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defconst *s03-indexed-result-contacts* '(("core" . "weight_q") ("core" . "exp_value")))

(local (defthmd s03-the-argument-contacts-are-part-of-the-original-work-observation
  (and (not (intersectp-equal (s03-output-keys (s260-operand-outputs))
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
       (not (intersectp-equal (s03-output-keys *s03-indexed-result-contacts*)
                              (svex-alist-keys *s03-extra-core-effect-probe-equations*))))
  :hints (("Goal" :in-theory (union-theories '((:e s03-output-keys) (:e svex-alist-keys)
                                             (:e intersectp-equal) (:e s260-operand-outputs))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-an-operand-contact-vector-outside-the-overlay-is-preserved
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s260-port-values paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths s260-port-values intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(defthmd s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-port-values (s260-operand-outputs) observed-pre)
                (s03-measured-paths (s260-operand-outputs) pre))
         (equal (s260-port-values *s03-indexed-result-contacts* observed-pre)
                (s03-measured-paths *s03-indexed-result-contacts* pre))))
  :hints (("Goal"
           :use (s03-the-argument-contacts-are-part-of-the-original-work-observation
                 (:instance s03-an-operand-contact-vector-outside-the-overlay-is-preserved
                            (paths (s260-operand-outputs))
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-an-operand-contact-vector-outside-the-overlay-is-preserved
                            (paths *s03-indexed-result-contacts*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env)))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-decoding-a-signed-source-operand-bit-vector-recovers-its-reference-value
  (implies (signed-byte-p 64 word)
    (equal (s260-pin-word (loghead 64 word) 64 t) word))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::cancel-loghead-under-logext acl2::logext-identity acl2::loghead-identity)
           :do-not-induct t))))

(defthmd s03-the-numbered-scalar-or-scratch-argument-is-the-value-in-the-actual-issue-observer
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (env (s03-source-edge-environment waited issue-pin common))
       ((mv & issue post) (s03-work-edge env))
       ((mv observed-issue &) (s03-core-effect-probe-pair env issue post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (template (nth arg operands))
       (bank (car template))
       (value (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg 4) (< arg (len operands))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (or (s03-ordinary-reference-bank-row bank)
                      (and (s03-scalar-bank-row bank) (equal template (list bank))))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (equal (s260-pin-word (nth arg (s260-port-values (s260-operand-outputs) observed-issue)) 64 t)
             value)))
  :hints (("Goal"
           :use (stories260k-fit03-the-numbered-sampled-scratch-argument-is-the-physical-issued-value
                 stories260k-fit03-the-numbered-sampled-scalar-argument-is-the-physical-issued-value
                 (:instance s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                            (env (s03-source-edge-environment
                                  (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                          prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration))))
                                  issue-pin (s260-source-configuration))))
                 (:instance s03-decoding-a-signed-source-operand-bit-vector-recovers-its-reference-value
                            (word (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction
                                                       (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance s03-decoding-a-signed-source-operand-bit-vector-recovers-its-reference-value
                            (word (acl2::tp-read
                                   (list (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                                   (acl2::tp-get :ram sampled) nil nil))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
