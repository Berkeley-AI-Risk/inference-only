(in-package "SV")
(include-book "source-head-service-decode"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "cursor-progress/cursor-progress" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-extracted-fit03-pre-head-decoder-has-the-reference-instruction-and-dimensions
  (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
    (equal (svexlist-eval (car *s03-head-schedule-equations*)
                         (list (cons "pc" pc) (cons "pos" pos)))
           (s14-progress-decode pc pos)))
  :rule-classes nil))

(local (defthmd s03-the-extracted-decoder-reads-the-current-program-counter-and-tape-position
  (equal (pairlis$ *s03-service-head-decode-inputs*
                   (s03-measured-paths *s03-service-head-decode-input-paths* pre))
         (list (cons "pc" (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
               (cons "pos" (svex-env-lookup (make-svar :name '("core" . "pos")) pre))))
  :hints (("Goal"
           :in-theory (enable s03-measured-paths pairlis$)))))

(defthm stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
  (b* (((mv & pre &) (s03-work-edge env))
       (pc (svex-env-lookup (make-svar :name '("core" . "pc")) pre))
       (pos (svex-env-lookup (make-svar :name '("core" . "pos")) pre)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
      (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre)
             (s14-progress-decode pc pos))))
  :hints (("Goal"
           :use (s03-source-head-measured-decode-uses-the-measured-coordinates
                 (:instance s03-the-extracted-decoder-reads-the-current-program-counter-and-tape-position
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-extracted-fit03-pre-head-decoder-has-the-reference-instruction-and-dimensions
                            (pc (svex-env-lookup (make-svar :name '("core" . "pc")) (mv-nth 1 (s03-work-edge env))))
                            (pos (svex-env-lookup (make-svar :name '("core" . "pos")) (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(car-cons cdr-cons (:e car) (:e svar) mv-nth (:e zp))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
