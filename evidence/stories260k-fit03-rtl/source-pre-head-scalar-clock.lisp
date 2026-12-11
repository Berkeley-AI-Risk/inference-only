(in-package "SV")
(include-book "source-pre-head-scalar-banks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-active-contacts"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-scalar-bank-row (bank)
  (assoc-equal bank *s14-scalar-bank-list*))

(defund s03-selected-scalar-word (bank words)
  (nth (position-equal bank (strip-cars *s14-scalar-bank-list*)) words))

(local (defthmd s03-a-selected-scalar-store-evaluates-only-its-decoded-update
  (b* ((row (s03-scalar-bank-row bank))
       (words (svexlist-eval (s14-scalar-write-spec *s14-scalar-bank-list* target store) cuts)))
    (implies (and row (bitp store))
      (equal (s03-selected-scalar-word bank words)
             (4vec-concat (nth 4 row)
                          (svex-env-lookup (if (and (equal store 1) (eq bank target)) "result" (nth 3 row)) cuts)
                          0))))
  :hints (("Goal"
           :cases ((equal store 1))
           :in-theory (enable s03-scalar-bank-row s03-selected-scalar-word
                              (:e s14-scalar-write-spec) nth bitp svexlist-eval svex-eval svex-apply)
           :do-not-induct t))))

(local (defthmd s03-a-selected-scalar-capture-evaluates-its-own-fetch-enable
  (b* ((row (s03-scalar-bank-row bank))
       (enable (svex-env-lookup (cadr row) cuts))
       (words (svexlist-eval (s03-scalar-source-expressions nil) cuts)))
    (implies (and row (bitp enable))
      (equal (s03-selected-scalar-word bank words)
             (4vec-concat (nth 4 row)
                          (svex-env-lookup (if (equal enable 1) (nth 3 row)
                                             (cadr (assoc-equal bank *s14-operand-ports*)))
                                           cuts)
                          0))))
  :hints (("Goal"
           :cases ((equal (svex-env-lookup (cadr (s03-scalar-bank-row bank)) cuts) 1))
           :in-theory (enable s03-scalar-bank-row s03-selected-scalar-word
                              (:e s03-scalar-source-expressions) nth bitp
                              svexlist-eval svex-eval svex-apply 4vec-?* 3vec-?*)
           :do-not-induct t))))

(local (defthmd s03-the-scalar-store-cut-has-the-measured-prior-word-and-result
  (b* ((row (s03-scalar-bank-row bank))
       (cut (s03-scalar-port-environment t pre)))
    (implies row
      (and (equal (svex-env-lookup (nth 3 row) cut)
                  (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts t) pre)))
           (equal (svex-env-lookup "result" cut) (s03-head-contact "result" pre)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row s03-selected-scalar-word
                              s03-scalar-port-environment (:e s03-scalar-locals)
                              (:e s03-scalar-contacts) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)
           :do-not-induct t))))

(local (defthmd s03-the-scalar-capture-cut-has-the-measured-stored-operand-and-enable
  (b* ((row (s03-scalar-bank-row bank))
       (cut (s03-scalar-port-environment nil pre)))
    (implies row
      (and (equal (svex-env-lookup (nth 3 row) cut)
                  (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts t) pre)))
           (equal (svex-env-lookup (cadr (assoc-equal bank *s14-operand-ports*)) cut)
                  (s03-selected-scalar-word bank (s03-measured-paths (s03-scalar-contacts nil) pre)))
           (equal (svex-env-lookup (cadr row) cut) (s03-head-contact (cadr row) pre)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row s03-selected-scalar-word
                              s03-scalar-port-environment (:e s03-scalar-locals)
                              (:e s03-scalar-contacts) (:e s260-child-paths)
                              s03-measured-paths s03-head-contact svex-env-lookup svex-env-fastlookup)
           :do-not-induct t))))

(defthm stories260k-fit03-a-pre-head-clock-updates-only-the-selected-physical-scalar-destination
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (pc (s03-head-contact "pc" pre))
       (store (s03-head-contact "store" pre))
       (target (caadr (nth pc *s14-pc-insns*)))
       (row (s03-scalar-bank-row bank))
       (before (s03-selected-scalar-word bank (s03-saved-scalar-words t prior)))
       (after (s03-selected-scalar-word bank (s03-saved-scalar-words t next))))
    (implies (and row (natp pc) (< pc 98) (bitp store))
      (equal after (4vec-concat (nth 4 row)
                                (if (and (equal store 1) (eq bank target))
                                    (s03-head-contact "result" pre)
                                  before)
                                0))))
  :hints (("Goal"
           :use (stories260k-fit03-the-pre-head-scalar-retirement-updates-exactly-the-reference-destination
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep t))
                 (:instance s03-the-scalar-store-cut-has-the-measured-prior-word-and-result
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-selected-scalar-store-evaluates-only-its-decoded-update
                            (cuts (s03-scalar-port-environment t (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (target (caadr (nth (s03-head-contact "pc" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                                               *s14-pc-insns*)))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '(s03-head-contact (:e svar) (:e booleanp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-a-physical-scalar-operand-captures-or-holds-at-its-measured-fetch-enable
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (row (s03-scalar-bank-row bank))
       (enable (s03-head-contact (cadr row) pre))
       (stored (s03-selected-scalar-word bank (s03-saved-scalar-words t prior)))
       (held (s03-selected-scalar-word bank (s03-saved-scalar-words nil prior)))
       (operand (s03-selected-scalar-word bank (s03-saved-scalar-words nil next))))
    (implies (and row (bitp enable))
      (equal operand (4vec-concat (nth 4 row) (if (equal enable 1) stored held) 0))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep t))
                 (:instance stories260k-fit03-the-nine-scalar-registers-and-operand-latches-update-from-actual-source-ports
                            (storep nil))
                 (:instance s03-the-scalar-capture-cut-has-the-measured-stored-operand-and-enable
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-a-selected-scalar-capture-evaluates-its-own-fetch-enable
                            (cuts (s03-scalar-port-environment nil (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))))
           :in-theory (union-theories '((:e booleanp) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
