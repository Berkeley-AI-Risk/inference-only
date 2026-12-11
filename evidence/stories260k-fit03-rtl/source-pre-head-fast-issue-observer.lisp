(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fast-engine-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-intake-memory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-noniterative-issue-class (code trained)
  (if (member-equal code '(5 6 7))
      (if (equal trained 1) :trained :general)
    :fast))

(local (defund s03-pre-head-issue-decode-agrees-p (pc pos)
  (b* ((decode (s14-progress-decode pc pos))
       (code (car decode))
       (trained (nth 6 decode))
       (insn (nth pc *s14-pc-insns*)))
    (and (unsigned-byte-p 4 code) (< code 15)
         (equal (nth code *s14-operation-order*) (car insn))
         (bitp trained)
         (implies (equal trained 1) (equal code 6))))))

(local (defun s03-check-pre-head-issue-decodes (count pos)
  (if (zp count)
      t
    (and (s03-pre-head-issue-decode-agrees-p (1- count) pos)
         (s03-check-pre-head-issue-decodes (1- count) pos)))))

(local (defun s03-check-all-pre-head-issue-decoder-rows (count)
  (if (zp count)
      t
    (and (s03-check-pre-head-issue-decodes 98 (1- count))
         (s03-check-all-pre-head-issue-decoder-rows (1- count))))))

(local (defthmd s03-a-checked-issue-decoder-position-covers-its-smaller-sites
  (implies (and (natp pc) (natp count) (< pc count)
                (s03-check-pre-head-issue-decodes count pos))
    (s03-pre-head-issue-decode-agrees-p pc pos))
  :hints (("Goal" :induct (s03-check-pre-head-issue-decodes count pos)
           :in-theory (enable s03-check-pre-head-issue-decodes)))))

(local (defthmd s03-a-checked-issue-decoder-table-covers-its-smaller-positions
  (implies (and (natp pos) (natp count) (< pos count)
                (s03-check-all-pre-head-issue-decoder-rows count))
    (s03-check-pre-head-issue-decodes 98 pos))
  :hints (("Goal" :induct (s03-check-all-pre-head-issue-decoder-rows count)
           :in-theory (enable s03-check-all-pre-head-issue-decoder-rows)))))

(local (defthmd s03-the-pre-head-opcode-and-trained-mode-agree-with-the-instruction-table
  (b* ((decode (s14-progress-decode pc pos))
       (code (car decode))
       (trained (nth 6 decode))
       (insn (nth pc *s14-pc-insns*)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
      (and (unsigned-byte-p 4 code) (< code 15)
           (equal (nth code *s14-operation-order*) (car insn))
           (bitp trained)
           (implies (equal trained 1) (equal code 6)))))
  :hints (("Goal"
           :use ((:instance s03-a-checked-issue-decoder-position-covers-its-smaller-sites (count 98))
                 (:instance s03-a-checked-issue-decoder-table-covers-its-smaller-positions (count 128)))
           :in-theory (e/d (s03-pre-head-issue-decode-agrees-p unsigned-byte-p integer-range-p)
                           (s14-progress-decode nth s03-check-pre-head-issue-decodes
                                                s03-check-all-pre-head-issue-decoder-rows))
           :do-not-induct t))))

(local (defthmd s03-the-observed-issue-contacts-are-the-working-issue-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre))
         (equal (s260-core-pin "op" observed-pre) (s03-head-contact "op" pre))
         (equal (s260-core-pin "multiply" observed-pre) (s03-head-contact "multiply" pre))
         (equal (s260-core-pin "use_w10" observed-pre) (s03-head-contact "use_w10" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-fast-issue-with-the-checked-controls-emits-one-compatible-engine-class
  (b* ((code (s260-core-pin "op" pre))
       (trained (s260-core-pin "use_w10" pre))
       (op (nth code *s14-operation-order*))
       (classes (s260-issued-computation pre post)))
    (implies (and (unsigned-byte-p 4 code) (< code 15) (not (member-equal code '(9 11)))
                  (bitp trained) (implies (equal trained 1) (equal code 6))
                  (equal (s260-core-pin "issue" pre) 1)
                  (equal (s260-core-pin "multiply" pre) (if (member-equal code '(5 6 7)) 1 0))
                  (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                  (equal (s260-pin '("core" "root" . "busy_q") post) 0))
      (and (equal classes (list (s03-noniterative-issue-class code trained)))
           (equal (s260-issue-events classes owner op args dst)
                  (list (list :issue owner op args dst))))))
  :hints (("Goal" :cases ((equal (s260-core-pin "op" pre) 0)
                          (equal (s260-core-pin "op" pre) 1)
                          (equal (s260-core-pin "op" pre) 2)
                          (equal (s260-core-pin "op" pre) 3)
                          (equal (s260-core-pin "op" pre) 4)
                          (equal (s260-core-pin "op" pre) 5)
                          (equal (s260-core-pin "op" pre) 6)
                          (equal (s260-core-pin "op" pre) 7)
                          (equal (s260-core-pin "op" pre) 8)
                          (equal (s260-core-pin "op" pre) 10)
                          (equal (s260-core-pin "op" pre) 12)
                          (equal (s260-core-pin "op" pre) 13)
                          (equal (s260-core-pin "op" pre) 14))
           :in-theory (e/d (s03-noniterative-issue-class s260-issued-computation s260-engine-launch
                            s260-issue-events member-equal bitp unsigned-byte-p integer-range-p)
                           (s260-core-pin s260-pin))
           :do-not-induct t))))

(defthmd s03-the-released-fast-pre-head-issue-is-on-the-one-reference-operation-class
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 2 i j k ell pos limit))
       (decode (s14-progress-decode pc pos))
       (code (car decode))
       (op (car (nth pc *s14-pc-insns*)))
       (classes (s260-issued-computation observed-pre observed-post)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (not (member-equal code '(9 11)))
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
      (and (equal classes (list (s03-noniterative-issue-class code (nth 6 decode))))
           (equal (s260-issue-events classes owner op args dst)
                  (list (list :issue owner op args dst))))))
  :hints (("Goal"
           :use (s03-the-pre-head-opcode-and-trained-mode-agree-with-the-instruction-table
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 2 i j k ell pos limit)))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (common (s260-source-configuration)))
                 (:instance s03-a-released-noniterative-pre-head-clock-keeps-both-engine-observations-idle
                            (age 2) (common (s260-source-configuration)))
                 (:instance s03-the-observed-issue-contacts-are-the-working-issue-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-a-fast-issue-with-the-checked-controls-emits-one-compatible-engine-class
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                             (s03-source-edge-environment prior pin (s260-source-configuration))
                                             (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration))))
                                             (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                        prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                              (s03-source-edge-environment prior pin (s260-source-configuration))
                                              (mv-nth 1 (s03-work-edge (s03-source-edge-environment
                                                                         prior pin (s260-source-configuration))))
                                              (mv-nth 2 (s03-work-edge (s03-source-edge-environment
                                                                         prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(nth len true-listp car-cons cdr-cons (:e zp) (:e bitp) (:e <)
                                          (:e binary-+) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
