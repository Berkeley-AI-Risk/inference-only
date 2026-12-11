(in-package "SV")
(include-book "source-pre-head-scratch-cursor"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-pre-head-scratch-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-ready-reference-argument-list-marks-each-requested-ordinary-key
  (implies (and (s03-ordinary-reference-bank-row bank)
                (member-equal key (s03-ordinary-reference-read-keys bank templates indexes))
                (acl2::s14-ready-scratch-args templates indexes marks))
    (acl2::s14-word-defined key marks))
  :hints (("Goal"
           :induct (s03-ordinary-reference-read-keys bank templates indexes)
           :in-theory (e/d (s03-ordinary-reference-read-keys s03-ordinary-reference-bank-row assoc-equal
                            acl2::s14-ready-scratch-args acl2::s14-outside-scratch member-equal)
                           (acl2::tp-address acl2::s14-word-defined))))))

(local (defthm s03-members-of-the-required-reads-agree-with-the-single-sampled-key
  (implies (and (member-equal key reads)
                (s03-each-ordinary-reference-read-is-the-sampled-key-p reads sampled-key))
    (equal key sampled-key))
  :hints (("Goal" :induct (s03-each-ordinary-reference-read-is-the-sampled-key-p reads sampled-key)
           :in-theory (enable s03-each-ordinary-reference-read-is-the-sampled-key-p member-equal)))
  :rule-classes nil))

(local (defthmd s03-a-required-live-intake-scratch-key-selects-the-enabled-port-address
  (implies (and (member-equal key (s03-ordinary-reference-read-keys bank (cddr insn) indexes))
                (s03-ordinary-scratch-controls-match-transaction-keys-p bank controls 0 1 store insn indexes))
    (and (equal (car controls) 1)
         (equal (s03-ordinary-reference-address-from-flat bank (cadr controls)) key)))
  :hints (("Goal"
           :use ((:instance s03-members-of-the-required-reads-agree-with-the-single-sampled-key
                            (reads (s03-ordinary-reference-read-keys bank (cddr insn) indexes))
                            (sampled-key (s03-ordinary-reference-address-from-flat bank (cadr controls)))))
           :in-theory (union-theories '(s03-ordinary-scratch-controls-match-transaction-keys-p member-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defund s03-ordinary-scratch-intake-address (bank pc pre)
  (cadr (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
         pc 0 1 0 (s03-pre-head-address-bindings pre))))

(local (defthmd s03-an-ordinary-intake-bank-is-a-listed-physical-array
  (implies (s03-ordinary-reference-bank-row bank)
    (and (member-equal (s03-ordinary-reference-bank-row bank) *s260-local-arrays*)
         (< 0 (caddr (s03-ordinary-reference-bank-row bank)))))
  :hints (("Goal" :in-theory (enable s03-ordinary-reference-bank-row assoc-equal member-equal)))))

(local (defthmd s03-the-ordinary-intake-address-uses-the-measured-cursor-and-selected-buses
  (b* ((pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
    (implies (equal (s03-pre-head-saved-cursor prior) (list 1 0 pc 0 i j k ell pos limit))
      (equal (s03-pre-head-address-bindings pre)
             (s03-reference-scratch-address-environment pc i j k ell pos
               (s03-head-contact "token_operand" pre) (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :use ((:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge (pins pin)))
           :in-theory (e/d (s03-pre-head-address-bindings s03-reference-scratch-address-environment
                            s03-measured-paths s03-head-contact (:e s260-address-input-paths))
                           (svex-env-lookup s03-work-edge s03-source-edge-environment mv-nth))
           :do-not-induct t))))

(defthm stories260k-fit03-a-released-intake-clock-reads-the-selected-marked-ordinary-reference-key-from-the-physical-array
  (b* (((mv & pre post) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (row (s03-ordinary-reference-bank-row bank))
       (insn (nth pc *s14-pc-insns*))
       (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
       (address (s03-ordinary-scratch-intake-address bank pc pre)))
    (implies (and row (natp pc) (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (member-equal key (s03-ordinary-reference-read-keys bank (cddr insn) indexes))
                  (acl2::s14-ready-scratch-args (cddr insn) indexes marks))
      (and (natp address) (< address (caddr row))
           (equal key (s03-ordinary-reference-address-from-flat bank address))
           (acl2::s14-word-defined key marks)
           (equal (svex-env-lookup (s260-array-q-key (car row)) post)
                  (s03-saved-ordinary-scratch-word row address prior)))))
  :hints (("Goal"
           :use (s03-an-ordinary-intake-bank-is-a-listed-physical-array
                 s03-the-ordinary-intake-address-uses-the-measured-cursor-and-selected-buses
                 (:instance s03-a-ready-reference-argument-list-marks-each-requested-ordinary-key
                            (templates (cddr (nth pc *s14-pc-insns*)))
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos))))
                 (:instance stories260k-fit03-every-live-ordinary-scratch-port-addresses-its-reference-transaction-keys
                            (age 0) (live 1) (store 0)
                            (token (s03-head-contact "token_operand" (mv-nth 1 (s03-work-edge
                                     (s03-source-edge-environment prior pin common)))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                    (s03-source-edge-environment prior pin common))))))
                 (:instance s03-a-required-live-intake-scratch-key-selects-the-enabled-port-address
                            (insn (nth pc *s14-pc-insns*)) (store 0)
                            (indexes (pairlis$ '(acl2::i acl2::j acl2::k acl2::ell acl2::pos) (list i j k ell pos)))
                            (controls (s03-pre-head-ordinary-scratch-controls (s03-ordinary-reference-bank-row bank)
                                      pc 0 1 0 (s03-pre-head-address-bindings (mv-nth 1 (s03-work-edge
                                                (s03-source-edge-environment prior pin common)))))))
                 (:instance s03-the-measured-ordinary-scratch-row-is-typed-on-every-released-live-pre-head-clock
                            (row (s03-ordinary-reference-bank-row bank)) (age 0))
                 (:instance stories260k-fit03-the-canonical-live-pre-head-clock-determines-each-physical-scratch-read-and-write
                            (row (s03-ordinary-reference-bank-row bank)) (age 0) (probe 0)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-ordinary-scratch-intake-address s03-ordinary-scratch-controls-fit-p
                                          unsigned-byte-p integer-range-p natp car-cons cdr-cons (:e bitp) (:e equal) (:e <))
                                        (theory 'minimal-theory)) '(mv-nth))
           :do-not-induct t))
  :rule-classes nil)
