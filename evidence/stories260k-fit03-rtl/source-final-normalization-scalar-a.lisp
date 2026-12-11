(in-package "SV")
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-scalar-a-register-and-operand-are-the-fourth-observed-words
  (and (equal (nth 3 (s03-measured-paths (s03-scalar-contacts t) pre)) (s03-head-contact "a_q" pre))
       (equal (nth 3 (s03-measured-paths (s03-scalar-contacts nil) pre)) (s03-head-contact "a_operand" pre)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-scalar-a-input-environments-bind-their-physical-contacts
  (let ((regs (s03-scalar-port-environment t pre))
        (latches (s03-scalar-port-environment nil pre)))
    (and (equal (svex-env-lookup "result" regs) (s03-head-contact "result" pre))
         (equal (svex-env-lookup "a_fetch" latches) (s03-head-contact "a_fetch" pre))
         (equal (svex-env-lookup "a_q" latches) (s03-head-contact "a_q" pre))
         (equal (svex-env-lookup "a_operand" latches) (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-decoded-division-retirement-writes-a-and-crops-the-result-to-64-bits
  (equal (nth 3 (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* (caadr (nth 96 *s14-pc-insns*)) 1) env))
         (4vec-concat 64 (svex-env-lookup "result" env) 0))
  :hints (("Goal"
           :in-theory (enable (:e s14-scalar-write-spec) nth svexlist-eval
                              svex-eval svex-apply)))))

(local (defthmd s03-the-saved-scalar-a-operand-updates-only-when-its-fetch-contact-is-asserted
  (implies (bitp (svex-env-lookup "a_fetch" env))
    (equal (nth 3 (svexlist-eval (s03-scalar-source-expressions nil) env))
           (4vec-concat 64 (if (equal (svex-env-lookup "a_fetch" env) 1)
                                (svex-env-lookup "a_q" env) (svex-env-lookup "a_operand" env)) 0)))
  :hints (("Goal" :cases ((equal (svex-env-lookup "a_fetch" env) 1))
           :in-theory (enable (:e s03-scalar-source-expressions) nth bitp
                              svexlist-eval svex-eval svex-apply 4vec-?* 3vec-?*)))))

(local (defthmd s03-the-64-bit-scalar-a-word-is-unchanged-by-its-register-width
  (implies (unsigned-byte-p 64 word) (equal (4vec-concat 64 word 0) word))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower 4vec 2vec-p 2vec->val)))))

(defthm stories260k-fit03-a-final-division-retirement-saves-its-measured-result-in-scalar-a
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (result (s03-head-contact "result" pre)))
    (implies (and (equal (s03-head-contact "pc" pre) 96) (equal (s03-head-contact "store" pre) 1)
                  (unsigned-byte-p 64 result))
      (equal (nth 3 (s03-saved-scalar-words t next)) result)))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 (:instance s03-the-scalar-a-input-environments-bind-their-physical-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-decoded-division-retirement-writes-a-and-crops-the-result-to-64-bits
                            (env (s03-scalar-port-environment t (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact (:e svar) (:e natp) (:e <) (:e bitp)
                                        s03-the-64-bit-scalar-a-word-is-unchanged-by-its-register-width)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(local (defthmd s03-the-saturation-operand-recipe-selects-a-as-its-first-argument
  (equal (car (svexlist-eval (s260-instruction-arguments 97) (s03-pre-head-operand-bindings pre)))
         (4vec-concat 64 (s03-head-contact "a_operand" pre) 0))
  :hints (("Goal"
           :in-theory (enable (:e s260-instruction-arguments) s03-pre-head-operand-bindings
                              (:e s260-operand-paths) (:e s260-operand-sources)
                              s03-measured-paths s03-head-contact svexlist-eval svex-eval svex-apply svex-env-lookup)))))

(defthm stories260k-fit03-the-final-saturation-issue-bus-uses-the-physical-saved-a-operand
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pins common))))
    (implies (and (equal (s03-head-contact "pc" pre) 97)
                  (unsigned-byte-p 64 (nth 3 (s03-saved-scalar-words nil prior))))
      (equal (s03-head-contact "arg0" pre) (nth 3 (s03-saved-scalar-words nil prior)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance stories260k-fit03-the-four-measured-issue-ports-select-the-reference-arguments-before-the-head
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-saturation-operand-recipe-selects-a-as-its-first-argument
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-scalar-a-register-and-operand-are-the-fourth-observed-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s260-operand-outputs)
                                        s03-the-64-bit-scalar-a-word-is-unchanged-by-its-register-width
                                        (:e svar) (:e natp) (:e <) (:e booleanp) car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

(defthm stories260k-fit03-the-final-saturation-fetch-latches-scalar-a-and-later-live-clocks-hold-it
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (word (if (equal age 0) (nth 3 (s03-saved-scalar-words t prior))
               (nth 3 (s03-saved-scalar-words nil prior)))))
    (implies (and (unsigned-byte-p 7 age) (unsigned-byte-p 64 word)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list 97 age 1)))
      (equal (nth 3 (s03-saved-scalar-words nil next)) word)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-final-normalization-clocks-fetch-only-the-reference-scalar-operands-at-slot-entry
                            (env (s03-source-edge-environment prior pins common)) (pc 97) (live 1))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance s03-the-scalar-a-register-and-operand-are-the-fourth-observed-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-scalar-a-input-environments-bind-their-physical-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-saved-scalar-a-operand-updates-only-when-its-fetch-contact-is-asserted
                            (env (s03-scalar-port-environment nil (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e svar) (:e <) (:e bitp) (:e booleanp)
                                        (:e unsigned-byte-p) (:e member-equal) cons-equal car-cons cdr-cons
                                        s03-the-64-bit-scalar-a-word-is-unchanged-by-its-register-width)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
