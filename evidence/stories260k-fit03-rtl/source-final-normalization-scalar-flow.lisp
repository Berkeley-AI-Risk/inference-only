(in-package "SV")
(include-book "source-final-normalization-scalar-enables"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-normalization-scalars (stored saved)
  (let ((words (s03-saved-scalar-words stored saved)))
    (list (nth 1 words) (nth 2 words) (nth 3 words))))

(local (defthmd s03-normalization-saved-scalar-contacts-use-words-one-through-three
  (let ((stored (s03-measured-paths (s03-scalar-contacts t) pre))
        (latched (s03-measured-paths (s03-scalar-contacts nil) pre)))
    (and (equal (nth 1 stored) (s03-head-contact "ss_q" pre))
         (equal (nth 2 stored) (s03-head-contact "den_q" pre))
         (equal (nth 3 stored) (s03-head-contact "a_q" pre))
         (equal (nth 1 latched) (s03-head-contact "ss_operand" pre))
         (equal (nth 2 latched) (s03-head-contact "den_operand" pre))
         (equal (nth 3 latched) (s03-head-contact "a_operand" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-head-contact s03-measured-paths (:e s03-scalar-contacts)
                                        (:e svar) car-cons cdr-cons nth (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-normalization-scalar-port-variables-denote-their-physical-contacts
  (let ((fetch (s03-scalar-port-environment nil pre))
        (store (s03-scalar-port-environment t pre)))
    (and (equal (svex-env-lookup "ss_fetch" fetch) (s03-head-contact "ss_fetch" pre))
         (equal (svex-env-lookup "den_fetch" fetch) (s03-head-contact "den_fetch" pre))
         (equal (svex-env-lookup "a_fetch" fetch) (s03-head-contact "a_fetch" pre))
         (equal (svex-env-lookup "ss_q" fetch) (s03-head-contact "ss_q" pre))
         (equal (svex-env-lookup "den_q" fetch) (s03-head-contact "den_q" pre))
         (equal (svex-env-lookup "a_q" fetch) (s03-head-contact "a_q" pre))
         (equal (svex-env-lookup "ss_operand" fetch) (s03-head-contact "ss_operand" pre))
         (equal (svex-env-lookup "den_operand" fetch) (s03-head-contact "den_operand" pre))
         (equal (svex-env-lookup "a_operand" fetch) (s03-head-contact "a_operand" pre))
         (equal (svex-env-lookup "ss_q" store) (s03-head-contact "ss_q" pre))
         (equal (svex-env-lookup "den_q" store) (s03-head-contact "den_q" pre))
         (equal (svex-env-lookup "a_q" store) (s03-head-contact "a_q" pre))
         (equal (svex-env-lookup "result" store) (s03-head-contact "result" pre))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-port-environment (:e s03-scalar-locals) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-normalization-latch-equations-capture-or-hold-independently
  (implies (and (bitp ss) (bitp den) (bitp a)
                (equal (svex-env-lookup "ss_fetch" cuts) ss)
                (equal (svex-env-lookup "den_fetch" cuts) den)
                (equal (svex-env-lookup "a_fetch" cuts) a))
    (let ((words (svexlist-eval (s03-scalar-source-expressions nil) cuts)))
      (and (equal (nth 1 words) (4vec-concat 48 (svex-env-lookup (if (equal ss 1) "ss_q" "ss_operand") cuts) 0))
           (equal (nth 2 words) (4vec-concat 48 (svex-env-lookup (if (equal den 1) "den_q" "den_operand") cuts) 0))
           (equal (nth 3 words) (4vec-concat 64 (svex-env-lookup (if (equal a 1) "a_q" "a_operand") cuts) 0)))))
  :hints (("Goal" :cases ((equal ss 1) (equal den 1) (equal a 1))
           :in-theory (enable (:e s03-scalar-source-expressions) nth bitp
                              svexlist-eval svex-eval svex-apply 4vec-?* 3vec-?*)))))

(local (defthmd s03-normalization-store-equations-select-one-scalar-or-hold
  (implies (and (member-equal pc '(90 91 92 93 94 95 96 97)) (bitp store))
    (let* ((destination (caadr (nth pc *s14-pc-insns*)))
           (words (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* destination store) cuts))
           (word (svex-env-lookup "result" cuts))
           (retire (equal store 1)))
      (and (equal (nth 1 words)
                  (4vec-concat 48 (if (and retire (member-equal pc '(90 91))) word
                                    (svex-env-lookup "ss_q" cuts)) 0))
           (equal (nth 2 words)
                  (4vec-concat 48 (if (and retire (member-equal pc '(92 93))) word
                                    (svex-env-lookup "den_q" cuts)) 0))
           (equal (nth 3 words)
                  (4vec-concat 64 (if (and retire (member-equal pc '(94 95 96))) word
                                    (svex-env-lookup "a_q" cuts)) 0)))))
  :hints (("Goal" :cases ((equal store 1))
           :in-theory (enable (:e s14-scalar-write-spec) nth bitp svexlist-eval svex-eval svex-apply)))))

(defthm stories260k-fit03-the-final-normalization-operand-latches-follow-the-measured-fetch-gates
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((list sum den a) (s03-normalization-scalars t prior))
       ((list old-sum old-den old-a) (s03-normalization-scalars nil prior))
       (fs (s03-head-contact "ss_fetch" pre))
       (fd (s03-head-contact "den_fetch" pre))
       (fa (s03-head-contact "a_fetch" pre)))
    (implies (and (bitp fs) (bitp fd) (bitp fa))
      (equal (s03-normalization-scalars nil next)
             (list (4vec-concat 48 (if (equal fs 1) sum old-sum) 0)
                   (4vec-concat 48 (if (equal fd 1) den old-den) 0)
                   (4vec-concat 64 (if (equal fa 1) a old-a) 0)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep nil))
                 (:instance s03-normalization-saved-scalar-contacts-use-words-one-through-three
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-normalization-scalar-port-variables-denote-their-physical-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-normalization-latch-equations-capture-or-hold-independently
                            (cuts (s03-scalar-port-environment nil (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (ss (s03-head-contact "ss_fetch" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (den (s03-head-contact "den_fetch" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (a (s03-head-contact "a_fetch" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-normalization-scalars (:e booleanp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-final-normalization-scalar-stores-write-the-measured-result-and-frame-other-words
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((list sum den a) (s03-normalization-scalars t prior))
       (pc (s03-head-contact "pc" pre))
       (store (s03-head-contact "store" pre))
       (word (s03-head-contact "result" pre))
       (retire (equal store 1)))
    (implies (and (member-equal pc '(90 91 92 93 94 95 96 97)) (bitp store))
      (equal (s03-normalization-scalars t next)
             (list (4vec-concat 48 (if (and retire (member-equal pc '(90 91))) word sum) 0)
                   (4vec-concat 48 (if (and retire (member-equal pc '(92 93))) word den) 0)
                   (4vec-concat 64 (if (and retire (member-equal pc '(94 95 96))) word a) 0)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports (storep t))
                 (:instance s03-normalization-saved-scalar-contacts-use-words-one-through-three
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-normalization-scalar-port-variables-denote-their-physical-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-normalization-store-equations-select-one-scalar-or-hold
                            (cuts (s03-scalar-port-environment t (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-normalization-scalars s03-head-contact s03-measured-paths
                                        (:e svar) car-cons cdr-cons (:e booleanp) member-equal (:e equal)
                                        (:e natp) (:e <) (:e not))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
