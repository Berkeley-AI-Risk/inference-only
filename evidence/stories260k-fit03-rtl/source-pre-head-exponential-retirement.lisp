(in-package "SV")
(include-book "source-pre-head-exponential-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-result-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-fault-checks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-two-exponential-opcodes-are-correct-at-every-position
  (implies (unsigned-byte-p 7 pos)
    (and (equal (car (s14-progress-decode 48 pos)) 2)
         (equal (car (s14-progress-decode 76 pos)) 2)))
  :rule-classes nil))

(local (defthmd s03-at-either-exponential-site-the-reached-decoder-selects-opcode-two
  (implies (and (member-equal pc '(48 76)) (unsigned-byte-p 7 pos))
    (and (< pc 98) (equal (car (s14-progress-decode pc pos)) 2)))
  :hints (("Goal"
           :use s03-the-two-exponential-opcodes-are-correct-at-every-position
           :in-theory (union-theories '(member-equal (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-exponential-cursor-has-a-seven-bit-position
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (unsigned-byte-p 7 pos))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
           :in-theory (union-theories '(nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-released-exponential-issue-saves-the-response-and-advances-to-age-three
  (b* (((mv issued issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (entry (list 1 0 pc 2 i j k ell pos limit))
       (after (list 1 0 pc 3 i j k ell pos limit)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (equal (s03-head-contact "exp_valid" issue) 1)
                  (equal (s03-head-contact "exp_fault" issue) 0)
                  (equal (s03-head-contact "exp_range" issue) 0)
                  (equal (s03-head-contact "exp_value" issue) value) (unsigned-byte-p 31 value)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0))
      (and (s14-progress-domain after) (equal (s03-pre-head-saved-cursor issued) after)
           (unsigned-byte-p 64 value) (equal (s03-saved-simple-alu-word issued) value))))
  :hints (("Goal"
           :use ((:instance s03-an-exponential-cursor-has-a-seven-bit-position (age 2))
                 s03-at-either-exponential-site-the-reached-decoder-selects-opcode-two
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 2) (pin issue-pin))
                 (:instance s03-the-measured-exponential-issue-with-a-good-response-cannot-raise-a-core-fault
                            (env (s03-source-edge-environment prior issue-pin common)))
                 (:instance s03-a-released-healthy-exponential-clock-keeps-the-instruction-until-store
                            (age 2) (pin issue-pin))
                 (:instance s03-the-physical-exponential-issue-saves-the-defined-reference-word (pin issue-pin)))
           :in-theory (set-difference-theories
                       (union-theories '((:e binary-+) (:e member-equal) (:e equal))
                                       (theory 'minimal-theory))
                       '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-exponential-hold-prefix-keeps-the-word-at-age-seven
  (b* ((entry (list 1 0 pc 3 i j k ell pos limit))
       (after (list 1 0 pc 7 i j k ell pos limit))
       (held (s03-service-state-after-pins hold-pins issued common)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor issued) entry)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (unsigned-byte-p 64 value) (equal (s03-saved-simple-alu-word issued) value))
      (and (s14-progress-domain after) (equal (s03-pre-head-saved-cursor held) after)
           (equal (s03-saved-simple-alu-word held) value))))
  :hints (("Goal"
           :use ((:instance s03-an-exponential-hold-prefix-preserves-the-instruction-and-has-no-new-issue
                            (age 3) (pins hold-pins) (prior issued))
                 (:instance stories260k-fit03-a-prefix-without-another-measured-issue-preserves-the-saved-simple-result
                            (pins hold-pins) (prior issued)))
           :in-theory (union-theories '((:e natp) (:e binary-+) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-released-age-seven-exponential-store-selects-the-held-result
  (b* ((cursor (list 1 0 pc 7 i j k ell pos limit))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common))))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (unsigned-byte-p 64 value) (equal (s03-saved-simple-alu-word prior) value))
      (and (equal (s03-head-contact "store" pre) 1)
           (equal (s03-head-contact "result" pre) value))))
  :hints (("Goal"
           :use ((:instance s03-an-exponential-cursor-has-a-seven-bit-position (age 7))
                 s03-at-either-exponential-site-the-reached-decoder-selects-opcode-two
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 7))
                 s03-an-exponential-retirement-reads-the-saved-simple-result)
           :in-theory (set-difference-theories
                       (union-theories '((:e member-equal) (:e equal)) (theory 'minimal-theory))
                       '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-a-released-exponential-slot-retires-the-exact-word-of-its-healthy-rom-response
  (b* (((mv issued issue &) (s03-work-edge (s03-source-edge-environment prior issue-pin common)))
       (held (s03-service-state-after-pins hold-pins issued common))
       ((mv & retirement &) (s03-work-edge (s03-source-edge-environment held retire-pin common)))
       (cursor (list 1 0 pc 2 i j k ell pos limit)))
    (implies (and (member-equal pc '(48 76)) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (equal (s03-head-contact "exp_valid" issue) 1)
                  (equal (s03-head-contact "exp_fault" issue) 0)
                  (equal (s03-head-contact "exp_range" issue) 0)
                  (equal (s03-head-contact "exp_value" issue) value) (unsigned-byte-p 31 value)
                  (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" issue) 0)
                  (equal (len hold-pins) 4) (s03-released-uncancelled-core-pin-prefix-p hold-pins issued common)
                  (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" retirement) 0))
      (and (equal (s03-head-contact "store" retirement) 1)
           (equal (s03-head-contact "result" retirement) value))))
  :hints (("Goal"
           :use (s03-the-released-exponential-issue-saves-the-response-and-advances-to-age-three
                 (:instance s03-the-exponential-hold-prefix-keeps-the-word-at-age-seven
                            (issued (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common)))))
                 (:instance s03-the-released-age-seven-exponential-store-selects-the-held-result
                            (pin retire-pin)
                            (prior (s03-service-state-after-pins hold-pins
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior issue-pin common))) common))))
           :in-theory (set-difference-theories (theory 'minimal-theory) '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
