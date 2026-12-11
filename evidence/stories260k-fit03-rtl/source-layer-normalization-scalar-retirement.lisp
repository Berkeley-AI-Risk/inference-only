(in-package "SV")
(include-book "source-final-normalization-scalar-flow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-layer-normalization-saved-sum-denominator-and-accumulator-are-stored-words-one-through-three
  (let ((stored (s03-measured-paths (s03-scalar-contacts t) pre)))
    (and (equal (nth 1 stored) (s03-head-contact "ss_q" pre))
         (equal (nth 2 stored) (s03-head-contact "den_q" pre))
         (equal (nth 3 stored) (s03-head-contact "a_q" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-layer-scalar-write-mux-uses-the-measured-result-and-old-words
  (let ((store (s03-scalar-port-environment t pre)))
    (and (equal (svex-env-lookup "ss_q" store) (s03-head-contact "ss_q" pre))
         (equal (svex-env-lookup "den_q" store) (s03-head-contact "den_q" pre))
         (equal (svex-env-lookup "a_q" store) (s03-head-contact "a_q" pre))
         (equal (svex-env-lookup "result" store) (s03-head-contact "result" pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-layer-normalization-store-equations-select-one-scalar-and-preserve-the-rest
  (implies (and (member-equal pc '(2 3 4 5 6 7 8 9 59 60 61 62 63 64 65 66)) (bitp store))
    (let* ((destination (caadr (nth pc *s14-pc-insns*)))
           (words (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* destination store) cuts))
           (word (svex-env-lookup "result" cuts))
           (retire (equal store 1)))
      (and (equal (nth 1 words)
                  (4vec-concat 48 (if (and retire (member-equal pc '(2 3 59 60))) word
                                    (svex-env-lookup "ss_q" cuts)) 0))
           (equal (nth 2 words)
                  (4vec-concat 48 (if (and retire (member-equal pc '(4 5 61 62))) word
                                    (svex-env-lookup "den_q" cuts)) 0))
           (equal (nth 3 words)
                  (4vec-concat 64 (if (and retire (member-equal pc '(6 7 8 63 64 65))) word
                                    (svex-env-lookup "a_q" cuts)) 0)))))
  :hints (("Goal" :cases ((equal store 1))
           :in-theory (enable (:e s14-scalar-write-spec) nth bitp svexlist-eval svex-eval svex-apply)))))

(defthm stories260k-fit03-layer-normalization-retirement-writes-only-the-decoded-physical-scalar
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((list sum den a) (s03-normalization-scalars t prior))
       (pc (s03-head-contact "pc" pre))
       (store (s03-head-contact "store" pre))
       (word (s03-head-contact "result" pre))
       (retire (equal store 1)))
    (implies (and (member-equal pc '(2 3 4 5 6 7 8 9 59 60 61 62 63 64 65 66)) (bitp store))
      (equal (s03-normalization-scalars t next)
             (list (4vec-concat 48 (if (and retire (member-equal pc '(2 3 59 60))) word sum) 0)
                   (4vec-concat 48 (if (and retire (member-equal pc '(4 5 61 62))) word den) 0)
                   (4vec-concat 64 (if (and retire (member-equal pc '(6 7 8 63 64 65))) word a) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance s03-layer-normalization-saved-sum-denominator-and-accumulator-are-stored-words-one-through-three
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-the-layer-scalar-write-mux-uses-the-measured-result-and-old-words
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-layer-normalization-store-equations-select-one-scalar-and-preserve-the-rest
                            (cuts (s03-scalar-port-environment t (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-normalization-scalars s03-head-contact s03-measured-paths
                                        (:e svar) car-cons cdr-cons (:e booleanp) member-equal (:e equal)
                                        (:e natp) (:e <) (:e not))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
