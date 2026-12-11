(in-package "SV")
(include-book "source-pre-head-numbered-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (include-book "centaur/bitops/equal-by-logbitp" :dir :system))

(local (defthm s03-cropping-the-signed-word-at-or-below-its-width-keeps-the-low-bits
  (implies (and (natp crop) (integerp width) (<= crop width))
    (equal (logapp crop (logext width word) high)
           (logapp crop word high)))
  :hints ((bitops::logbitp-reasoning))))

(local (defthmd s03-a-sixty-four-bit-crop-absorbs-the-matching-sign-extension
  (equal (4vec-concat 64 (4vec-sign-ext 64 word) 0)
         (4vec-concat 64 word 0))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-sign-ext)))))

(local (defthmd s03-each-named-scalar-issue-operand-selects-its-physical-latched-port
  (b* ((bank (car operand))
       (row (s03-scalar-bank-row bank))
       (port (cadr (assoc-eq bank *s14-operand-ports*))))
    (implies row
      (equal (svex-eval (s14-operand-expression operand) (s03-pre-head-operand-bindings pre))
             (4vec-concat 64 (4vec-sign-ext (nth 4 row) (s03-head-contact port pre)) 0))))
  :hints (("Goal"
           :in-theory (e/d (s03-scalar-bank-row assoc-equal s14-operand-expression s14-read-bank
                            s03-pre-head-operand-bindings s03-measured-paths s03-head-contact
                            (:e s260-operand-paths) (:e s260-operand-sources)
                            svex-eval svex-apply svex-env-lookup
                            s03-a-sixty-four-bit-crop-absorbs-the-matching-sign-extension)
                           (4vec-concat 4vec-sign-ext))
           :do-not-induct t))))

(local (defthmd s03-the-named-scalar-operand-contact-is-the-corresponding-measured-latch
  (implies (s03-scalar-bank-row bank)
    (equal (s03-head-contact (cadr (assoc-eq bank *s14-operand-ports*)) pre)
           (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts nil) pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-scalar-bank-row assoc-equal s03-selected-scalar-word
                            (:e s03-scalar-contacts) s03-measured-paths s03-head-contact nth)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-encoded-named-scalar-word-sign-extends-to-its-reference-integer
  (implies (and (posp width) (signed-byte-p width word))
    (equal (4vec-concat 64 (4vec-sign-ext width (loghead width word)) 0)
           (loghead 64 word)))
  :hints (("Goal"
           :in-theory (enable 4vec-concat 4vec-sign-ext 4vec->upper 4vec->lower 4vec
                              2vec-p 2vec->val bitops::cancel-loghead-under-logext acl2::logext-identity)))))

(local (defthmd s03-each-named-scalar-issue-latch-has-positive-width
  (implies (s03-scalar-bank-row bank)
    (posp (nth 4 (s03-scalar-bank-row bank))))
  :hints (("Goal" :in-theory (enable s03-scalar-bank-row assoc-equal)))))

(defthmd s03-a-named-scalar-issue-word-encodes-the-fitted-signed-reference-value-in-its-latch
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (pc (s03-head-contact "pc" pre))
       (args (cddr (nth pc *s14-pc-insns*)))
       (bank (car (nth arg args)))
       (row (s03-scalar-bank-row bank))
       (width (nth 4 row)))
    (implies (and (natp pc) (< pc 98) (natp arg) (< arg 4) (< arg (len args))
                  row (signed-byte-p width word)
                  (equal (s03-selected-scalar-word bank (s03-saved-scalar-words nil prior))
                         (loghead width word)))
      (equal (nth arg (s03-measured-paths (s260-operand-outputs) pre))
             (loghead 64 word))))
  :hints (("Goal"
           :use ((:instance s03-the-measured-numbered-pre-head-issue-word-evaluates-its-own-operand-template
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep nil) (pins pin))
                 (:instance s03-each-named-scalar-issue-operand-selects-its-physical-latched-port
                            (operand (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge
                                                                 (s03-source-edge-environment prior pin common))))
                                                         *s14-pc-insns*))))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-named-scalar-operand-contact-is-the-corresponding-measured-latch
                            (bank (car (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge
                                                                 (s03-source-edge-environment prior pin common))))
                                                              *s14-pc-insns*)))))
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-each-named-scalar-issue-latch-has-positive-width
                            (bank (car (nth arg (cddr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge
                                                                 (s03-source-edge-environment prior pin common))))
                                                              *s14-pc-insns*))))))
                 (:instance s03-the-encoded-named-scalar-word-sign-extends-to-its-reference-integer
                            (width (nth 4 (s03-scalar-bank-row (car (nth arg (cddr (nth
                                                (s03-head-contact "pc" (mv-nth 1 (s03-work-edge
                                                   (s03-source-edge-environment prior pin common)))) *s14-pc-insns*)))))))))
           :in-theory (union-theories '((:e booleanp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
