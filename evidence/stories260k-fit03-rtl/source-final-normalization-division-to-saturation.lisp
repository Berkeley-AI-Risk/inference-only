(in-package "SV")
(include-book "source-final-normalization-scalar-a"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-final-normalization-division"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthm stories260k-fit03-after-a-final-division-the-next-saturation-issue-receives-its-retired-word
  (b* (((mv after-division division &) (s03-work-edge (s03-source-edge-environment prior division-pin common)))
       ((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment after-division fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (result (s03-head-contact "result" division)))
    (implies (and (equal (s03-head-contact "pc" division) 96) (equal (s03-head-contact "store" division) 1)
                  (unsigned-byte-p 64 result)
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) '(97 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(97 1 1))
                  (equal (s03-head-contact "pc" issue) 97))
      (equal (s03-head-contact "arg0" issue) result)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-a-final-division-retirement-saves-its-measured-result-in-scalar-a
                            (pins division-pin))
                 (:instance stories260k-fit03-the-final-saturation-fetch-latches-scalar-a-and-later-live-clocks-hold-it
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior division-pin common))))
                            (pins fetch-pin) (age 0))
                 (:instance stories260k-fit03-the-final-saturation-fetch-latches-scalar-a-and-later-live-clocks-hold-it
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior division-pin common))) fetch-pin common))))
                            (pins wait-pin) (age 1))
                 (:instance stories260k-fit03-the-final-saturation-issue-bus-uses-the-physical-saved-a-operand
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                     (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior division-pin common))) fetch-pin common)))
                                     wait-pin common))))
                            (pins issue-pin)))
           :in-theory (union-theories '((:e unsigned-byte-p) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-a-final-division-retiring-its-reference-word-feeds-the-exact-saturation-argument
  (b* (((mv after-division division &) (s03-work-edge (s03-source-edge-environment prior division-pin common)))
       ((mv after-fetch fetch &) (s03-work-edge (s03-source-edge-environment after-division fetch-pin common)))
       ((mv after-wait waiting &) (s03-work-edge (s03-source-edge-environment after-fetch wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment after-wait issue-pin common)))
       (ref-division (acl2::s03-reference-final-normalization-division lane rom tape)))
    (implies (and (natp lane) (equal (s03-head-contact "pc" division) 96) (equal (s03-head-contact "store" division) 1)
                  (equal (s03-head-contact "result" division) (loghead 64 (nth 3 ref-division)))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* fetch) '(97 0 1))
                  (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* waiting) '(97 1 1))
                  (equal (s03-head-contact "pc" issue) 97))
      (equal (s03-head-contact "arg0" issue)
             (loghead 64 (acl2::s03-reference-final-normalization-divided-word lane rom tape)))))
  :hints (("Goal"
           :use (stories260k-fit03-after-a-final-division-the-next-saturation-issue-receives-its-retired-word
                 (:instance acl2::stories260k-fit03-the-final-normalization-division-retirement-supplies-the-next-saturation-argument
                            (acl2::lane lane) (acl2::tape tape) (acl2::rom rom)))
           :in-theory (union-theories '(bitops::unsigned-byte-p-of-loghead (:e integerp) (:e <) (:e nfix))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
