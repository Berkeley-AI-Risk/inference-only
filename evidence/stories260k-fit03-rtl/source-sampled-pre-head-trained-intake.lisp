(in-package "SV")
(include-book "source-sampled-pre-head-trained-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-numbered-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-trained-weight-site-is-a-pre-head-program-counter
  (implies (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
    (and (natp pc) (< pc 98)))
  :hints (("Goal" :in-theory (enable member-equal)))))

(local (defthmd s03-the-second-operand-at-a-trained-site-selects-the-fitted-coefficient-port
  (let ((operands (cddr (nth pc *s14-pc-insns*))))
    (implies (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
      (and (natp pc) (< pc 98) (< 1 (len operands))
           (equal (svex-eval (s14-operand-expression (nth 1 operands)) (s03-pre-head-operand-bindings pre))
                  (4vec-concat 64 (4vec-sign-ext 10 (s03-head-contact "weight_q" pre)) 0)))))
  :hints (("Goal"
           :in-theory (e/d (s03-pre-head-operand-bindings s03-measured-paths s03-head-contact
                            (:e s14-operand-expression) (:e s260-operand-sources) (:e s260-operand-paths)
                            svex-eval svex-apply svex-env-lookup)
                           (4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (defthmd s03-the-ten-bit-coefficient-rail-sign-extends-to-the-reference-word
  (implies (signed-byte-p 10 coefficient)
    (equal (4vec-concat 64 (4vec-sign-ext 10 (loghead 10 coefficient)) 0)
           (loghead 64 coefficient)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val
                              bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(local (defthmd s03-the-measured-trained-issue-word-encodes-the-signed-coefficient
  (b* ((pre (mv-nth 1 (s03-work-edge env)))
       (pc (s03-head-contact "pc" pre)))
    (implies (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (signed-byte-p 10 coefficient)
                  (equal (s03-head-contact "weight_q" pre) (loghead 10 coefficient)))
      (equal (nth 1 (s03-measured-paths (s260-operand-outputs) pre)) (loghead 64 coefficient))))
  :hints (("Goal"
           :use ((:instance s03-the-second-operand-at-a-trained-site-selects-the-fitted-coefficient-port
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (pre (mv-nth 1 (s03-work-edge env))))
                 s03-the-ten-bit-coefficient-rail-sign-extends-to-the-reference-word
                 (:instance s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template (arg 1)))
           :in-theory (union-theories '((:e equal) (:e natp) (:e <))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-two-released-trained-intake-clocks-expose-the-weight-address-and-issue-site
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (< pc 98)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (equal (s03-head-contact "pc" fetch) pc)
           (equal (s03-head-contact "pc" issue) pc)
           (equal (s03-pre-head-address-bindings fetch)
                  (pairlis$ *s260-address-variables*
                            (list pc i j k ell pos (s03-head-contact "token_operand" fetch)
                                                   (s03-head-contact "arg0" fetch))))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) (list pc 0 1))
           (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* wait) (list pc 1 1)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-released-fetch-and-wait-clocks-advance-any-pre-head-instruction-without-an-engine-request
                            (age 1) (pin wait-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 0) (pin fetch-pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 1) (pin wait-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (pin issue-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                      (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                      wait-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                       (union-theories '((:e member-equal) (:e binary-+) (:e equal)) (theory 'minimal-theory))
                       '(mv-nth))
           :do-not-induct t))))

(local (defthmd s03-an-aligned-sampled-cursor-is-in-the-compiled-progress-domain
  (implies (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
    (s14-progress-domain (s03-pre-head-saved-cursor prior)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p) (theory 'minimal-theory))))))

(local (defthmd s03-the-reached-trained-intake-cursor-has-the-physical-weight-address-widths
  (implies (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
    (and (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 3 ell)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
           :in-theory (union-theories '(nth car-cons cdr-cons eql (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-the-released-trained-weight-read-and-issue-carry-the-exact-reference-coefficient
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (word (cadr (nth 1 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (signed-byte-p 10 word)
           (equal (s03-head-contact "weight_q" issue) (loghead 10 word))
           (equal (nth 1 (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word)))))
  :hints (("Goal"
           :use (s03-a-trained-weight-site-is-a-pre-head-program-counter
                 s03-two-released-trained-intake-clocks-expose-the-weight-address-and-issue-site
                 (:instance s03-an-aligned-sampled-cursor-is-in-the-compiled-progress-domain
                            (rom (acl2::stories260k-fixed-rom)))
                 s03-the-reached-trained-intake-cursor-has-the-physical-weight-address-widths
                 (:instance s03-a-reached-pre-head-trained-weight-is-the-second-argument-of-the-sampled-reference-transaction
                            (age 0)
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                      prior fetch-pin (s260-source-configuration)))))))
                 (:instance stories260k-fit03-a-trained-weight-fetch-and-disabled-wait-clock-deliver-the-reference-coefficient-to-issue
                            (lane i) (column j) (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                      prior fetch-pin (s260-source-configuration))))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                      prior fetch-pin (s260-source-configuration)))))))
                 (:instance s03-the-measured-trained-issue-word-encodes-the-signed-coefficient
                            (env (s03-source-edge-environment
                                   (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                     wait-pin (s260-source-configuration))))
                                   issue-pin (s260-source-configuration)))
                            (coefficient (cadr (nth 1 (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))))
           :in-theory (set-difference-theories
                       (union-theories '(car-cons cdr-cons (:e equal))
                                       (theory 'minimal-theory))
                       '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
