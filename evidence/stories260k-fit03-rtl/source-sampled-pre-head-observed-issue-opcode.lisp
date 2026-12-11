(in-package "SV")
(include-book "source-pre-head-reference-opcodes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-observer-reads-the-unshadowed-working-pc-and-opcode
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre))
         (equal (s260-core-pin "op" observed-pre) (s03-head-contact "op" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-pre-head-issue-observer-decodes-the-current-sampled-reference-opcode
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (code (s260-core-pin "op" observed-pre))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s260-core-pin "pc" observed-pre) pc)
           (equal code (car (s14-progress-decode pc pos)))
           (equal (and (natp code) (nth code *s14-operation-order*)) (car tx))
           (equal (car tx) (car (nth pc *s14-pc-insns*))))))
  :hints (("Goal"
           :use ((:instance s03-the-observer-reads-the-unshadowed-working-pc-and-opcode
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (common (s260-source-configuration)))
                 s03-the-fit03-pre-head-decoder-encodes-the-reference-template-operation
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (set-difference-theories
                        (union-theories '(unsigned-byte-p integer-range-p natp len true-listp nth
                                          car-cons cdr-cons (:e zp) (:e binary-+) (:e <) (:e expt))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
