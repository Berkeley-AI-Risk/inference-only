(in-package "SV")
(include-book "source-pre-head-observed-scalar-writes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-scalar-retirement-lane-uses-the-actual-model-register-and-width
  (let ((row (s03-scalar-bank-row bank)))
    (implies row
      (and (equal (assoc-equal bank *s14-model-banks*) row)
           (equal (car row) bank) (cadddr row)
           (equal (cadddr row) (nth 3 row))
           (equal (caddr (assoc-equal bank *s14-operand-ports*)) (nth 4 row))
           (posp (nth 4 row)) (<= (nth 4 row) 64) (not (member-equal bank '(:kc :vc))))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row assoc-equal member-equal)
           :do-not-induct t))))

(local (defthmd s03-a-scalar-retirement-lane-does-not-modify-its-singleton-write-by-appending-nothing
  (equal (append (s260-observed-lane gate bank address value) nil)
         (s260-observed-lane gate bank address value))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-scalar-single-bank-write-row-uses-the-observed-gate-and-stored-word
  (let ((row (s03-scalar-bank-row bank)))
    (implies row
      (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) t pre post)
             (s260-observed-lane (s260-scalar-write-gate bank (s260-core-pin "pc" pre) (s260-core-pin "store" pre))
               bank (list bank) (s260-pin-word (s260-core-pin (nth 3 row) post) (nth 4 row) t)))))
  :hints (("Goal"
           :use (s03-a-scalar-retirement-lane-uses-the-actual-model-register-and-width)
           :in-theory (union-theories '(s260-local-bank-rows car-cons cdr-cons (:e binary-append)
                                        s03-a-scalar-retirement-lane-does-not-modify-its-singleton-write-by-appending-nothing
                                        (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-scalar-write-observer-uses-the-actual-core-pc-and-store-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre))
         (equal (s260-core-pin "store" observed-pre) (s03-head-contact "store" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-scalar-retirement-word-retains-its-signed-value-when-cropped-and-observed
  (implies (and (posp width) (<= width 64) (signed-byte-p width value))
    (equal (s260-pin-word (4vec-concat width (loghead 64 value) 0) width t) value))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::loghead-of-loghead-2 bitops::cancel-loghead-under-logext
                              acl2::logext-identity acl2::loghead-identity)
           :do-not-induct t))))

(defthmd s03-an-actual-scalar-retirement-bank-reports-only-the-selected-reference-write
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (target (caadr (nth pc *s14-pc-insns*)))
       (row (s03-scalar-bank-row bank)))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (implies (eq bank target)
                    (and (signed-byte-p (nth 4 row) value)
                         (equal (s03-head-contact "result" pre) (loghead 64 value)))))
      (equal (s260-local-bank-rows (list (assoc-equal bank *s14-model-banks*)) t observed-pre observed-post)
             (if (eq bank target) (list (list bank (list bank) value)) nil))))
  :hints (("Goal"
           :use (s03-a-scalar-retirement-lane-uses-the-actual-model-register-and-width
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (common (s260-source-configuration)))
                 (:instance s03-the-scalar-write-observer-uses-the-actual-core-pc-and-store-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-scalar-write-observer-enables-only-the-decoded-retirement-bank (store 1))
                 (:instance stories260k-fit03-a-pre-head-clock-updates-only-the-selected-physical-scalar-destination
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-scalar-write-observer-reads-the-actual-next-stored-register
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-a-scalar-retirement-word-retains-its-signed-value-when-cropped-and-observed
                            (width (nth 4 (s03-scalar-bank-row bank))))
                 (:instance s03-the-scalar-single-bank-write-row-uses-the-observed-gate-and-stored-word
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s260-observed-lane (:e bitp) (:e equal)) (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
