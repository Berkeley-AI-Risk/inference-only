(in-package "SV")
(include-book "source-pre-head-scalar-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-bank-strobes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-selected-scalar-fetch-is-one-of-the-measured-strobe-paths
  (let ((row (s03-scalar-bank-row bank)))
    (implies row
      (equal (s03-selected-scalar-word bank (s03-measured-paths *s03-pre-head-bank-strobe-paths* pre))
             (s03-head-contact (cadr row) pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-selected-scalar-word s03-scalar-bank-row assoc-equal
                            s03-measured-paths s03-head-contact)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defun s03-bank-list-has-no-separate-write-strobes-p (banks)
  (or (endp banks)
      (and (not (caddar banks)) (s03-bank-list-has-no-separate-write-strobes-p (cdr banks))))))

(local (defun s03-reference-scalar-fetch-flags (banks operands readp)
  (if (endp banks) nil
    (cons (if (and readp (s14-uses-bank operands (caar banks))) 1 0)
          (s03-reference-scalar-fetch-flags (cdr banks) operands readp)))))

(local (defthmd s03-filtering-a-strobe-vector-keeps-the-scalar-read-prefix
  (implies (s03-bank-list-has-no-separate-write-strobes-p scalars)
    (equal (take (len scalars)
                 (s260-real-bank-flags (append scalars arrays)
                   (append (s14-expected-bank-flags (append scalars arrays) operands target readp writep)
                           other-strobes)))
           (s03-reference-scalar-fetch-flags scalars operands readp)))
  :hints (("Goal"
           :induct (s03-reference-scalar-fetch-flags scalars operands readp)
           :in-theory (e/d (s03-reference-scalar-fetch-flags s03-bank-list-has-no-separate-write-strobes-p
                            s14-expected-bank-flags s260-real-bank-flags s14-b binary-append take len)
                           (s14-uses-bank))))))

(local (defthmd s03-a-numeric-slot-of-a-cons-recurs-on-the-rest
  (equal (nth n (cons first rest)) (if (zp n) first (nth (1- n) rest)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-exact-bank-layout-has-the-nine-scalar-flags-first
  (equal (take 9 (s260-real-bank-flags *s14-model-banks*
                    (append (s14-expected-bank-flags *s14-model-banks* operands target readp writep)
                            other-strobes)))
         (s03-reference-scalar-fetch-flags *s14-scalar-bank-list* operands readp))
  :hints (("Goal"
           :use ((:instance s03-filtering-a-strobe-vector-keeps-the-scalar-read-prefix
                            (scalars *s14-scalar-bank-list*) (arrays (nthcdr 9 *s14-model-banks*))))
           :in-theory (union-theories '((:e nthcdr) (:e len) (:e append)
                                        (:e s03-bank-list-has-no-separate-write-strobes-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-named-scalar-selects-its-expected-fetch-flag
  (implies (s03-scalar-bank-row bank)
    (equal (s03-selected-scalar-word bank (s03-reference-scalar-fetch-flags *s14-scalar-bank-list* operands readp))
           (if (and readp (s14-uses-bank operands bank)) 1 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-scalar-bank-row s03-selected-scalar-word
                            s03-reference-scalar-fetch-flags s03-a-numeric-slot-of-a-cons-recurs-on-the-rest
                            assoc-equal)
                           (s14-uses-bank nth))
           :do-not-induct t))))

(local (defthmd s03-a-named-scalar-strobe-slot-is-within-both-physical-prefixes
  (let ((slot (position-equal bank (strip-cars *s14-scalar-bank-list*))))
    (implies (s03-scalar-bank-row bank)
      (and (equal (nfix slot) slot)
           (< (nfix slot) (nfix 9))
           (< (nfix slot) (nfix *s03-pre-head-bank-strobe-count*)))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row assoc-equal)
           :do-not-induct t))))

(local (defthmd s03-a-raw-physical-strobe-slot-in-the-first-nine-is-its-scalar-fetch-flag
  (implies (< (nfix slot) (nfix 9))
    (equal (nth slot (s260-real-bank-flags *s14-model-banks*
                        (append (s14-expected-bank-flags *s14-model-banks* operands target readp writep)
                                other-strobes)))
           (nth slot (s03-reference-scalar-fetch-flags *s14-scalar-bank-list* operands readp))))
  :hints (("Goal"
           :use (s03-the-exact-bank-layout-has-the-nine-scalar-flags-first
                 (:instance acl2::nth-of-take
                            (acl2::i slot) (acl2::n 9)
                            (acl2::l (s260-real-bank-flags *s14-model-banks*
                                      (append (s14-expected-bank-flags *s14-model-banks* operands target readp writep)
                                              other-strobes)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-the-scalar-fetch-prefix-of-the-bank-flags-is-selected-by-the-reference-template
  (let* ((instruction (nth pc *s14-pc-insns*))
         (readp (and (equal live 1) (equal age 0)))
         (flags (take *s03-pre-head-bank-strobe-count*
                      (s260-real-bank-flags *s14-model-banks* (s14-contract-flags pc age live store)))))
    (implies (s03-scalar-bank-row bank)
      (equal (s03-selected-scalar-word bank flags)
             (if (and readp (s14-uses-bank (cddr instruction) bank)) 1 0))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-contract-flags
                                        s03-a-raw-physical-strobe-slot-in-the-first-nine-is-its-scalar-fetch-flag
                                        s03-selected-scalar-word acl2::nth-of-take
                                        (:e strip-cars) (:e position-equal) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :use (s03-a-named-scalar-strobe-slot-is-within-both-physical-prefixes
                 (:instance s03-a-named-scalar-selects-its-expected-fetch-flag
                            (operands (cddr (nth pc *s14-pc-insns*)))
                            (readp (and (equal live 1) (equal age 0)))))
           :do-not-induct t))))

(local (defthmd s03-the-access-miter-inputs-project-the-observed-execution-contacts
  (implies (equal (s03-measured-paths
                   '(("core" . "pc") ("core" . "age") ("core" . "ii")
                     ("core" . "jj") ("core" . "live") ("core" . "store")) pre)
                  (list pc age i j 1 store))
    (equal (s03-measured-paths *s03-pre-head-bank-strobe-input-paths* pre)
           (list pc age 1 store)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths cons-equal) (svex-env-lookup))))))

(defthm stories260k-fit03-the-released-pre-head-scalar-fetch-enable-selects-exactly-a-required-age-zero-source
  (b* ((env (s03-source-edge-environment prior pin common))
       (pre (mv-nth 1 (s03-work-edge env)))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (row (s03-scalar-bank-row bank))
       (operands (cddr (nth pc *s14-pc-insns*))))
    (implies (and row (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (natp pc) (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s03-head-contact (cadr row) pre)
             (if (and (equal age 0) (s14-uses-bank operands bank)) 1 0))))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                 (:instance stories260k-fit03-the-measured-pre-head-memory-strobes-are-the-reference-instructions-read-and-write-flags
                            (env (s03-source-edge-environment prior pin common)) (live 1)
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
                 (:instance s03-the-access-miter-inputs-project-the-observed-execution-contacts
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common))))))
                 (:instance s03-the-selected-scalar-fetch-is-one-of-the-measured-strobe-paths
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))
                 (:instance s03-the-scalar-fetch-prefix-of-the-bank-flags-is-selected-by-the-reference-template
                            (live 1)
                            (store (s03-head-contact "store" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin common)))))))
           :in-theory (union-theories '(len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e bitp) (:e equal) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
