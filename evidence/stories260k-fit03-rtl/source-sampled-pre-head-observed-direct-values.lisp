(in-package "SV")
(include-book "source-pre-head-observed-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-operand-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-literal-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-trained-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-combined-observer-decodes-the-exact-encoded-working-operand
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (signed-byte-p 64 value)
                  (equal (nth arg (s03-measured-paths (s260-operand-outputs) pre))
                         (loghead 64 value)))
      (equal (s260-pin-word (nth arg (s260-port-values (s260-operand-outputs) observed-pre)) 64 t)
             value)))
  :hints (("Goal"
           :use (s03-the-combined-core-observer-uses-the-exact-source-operand-and-indexed-result-ports
                 (:instance s03-an-issued-signed-word-recovers-the-reference-value-from-its-bit-encoding
                            (width 64) (word value)))
           :in-theory (set-difference-theories
                        (union-theories '((:e posp) (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-a-numbered-reference-literal-is-the-exact-value-in-the-observed-pre-head-issue
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (templates (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (literal (nth arg templates))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled))
                  (natp pc) (< pc 98) (natp arg) (< arg 4) (< arg (len templates))
                  (integerp literal)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (nth arg args) (list :immediate literal))
           (equal (s260-pin-word (nth arg (s260-port-values (s260-operand-outputs) observed-pre)) 64 t)
                  literal))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-literal-operand-of-the-active-sampled-instruction-is-its-measured-issue-word
                            (age 2) (common (s260-source-configuration)))
                 (:instance s03-the-combined-observer-decodes-the-exact-encoded-working-operand
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))
                            (value (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-observed-trained-and-rotary-operands-are-the-exact-sampled-reference-words
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (env (s03-source-edge-environment waited issue-pin common))
       ((mv & issue post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env issue post))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (site (s03-rotary-site-operand pc))
       (value (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) entry) (consp (acl2::tp-get :plan sampled))
                  (or (and (equal arg 1) (member-equal pc '(6 11 15 19 54 63 68 72 85 94)))
                      (and site (equal arg (car site))))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (equal (s260-pin-word (nth arg (s260-port-values (s260-operand-outputs) observed-pre)) 64 t)
             value)))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-trained-weight-read-and-issue-carry-the-exact-reference-coefficient
                 stories260k-fit03-the-released-rotary-operand-read-and-issue-carry-the-exact-sampled-reference-word
                 (:instance bitops::signed-byte-p-incr
                            (bitops::a 10) (bitops::b 64)
                            (bitops::x (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction
                                              (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance bitops::signed-byte-p-incr
                            (bitops::a 16) (bitops::b 64)
                            (bitops::x (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction
                                              (acl2::stories260k-fixed-rom) sampled))))))
                 (:instance s03-the-combined-observer-decodes-the-exact-encoded-working-operand
                            (env (s03-source-edge-environment
                                 (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                         prior fetch-pin (s260-source-configuration))))
                                     wait-pin (s260-source-configuration))))
                                 issue-pin (s260-source-configuration)))
                            (value (cadr (nth arg (cadr (acl2::s03-sampled-decoded-transaction
                                                        (acl2::stories260k-fixed-rom) sampled)))))))
           :in-theory (union-theories '((:e <) (:e integerp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
