(in-package "SV")
(include-book "source-observer" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/service-v2"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

; Re-certify the read-order algebra from the fit14 source-RTL proof with
; fit03's reference library. These lemmas use the shared row decoder,
; mux-role inventory and V2 matcher. No greedy trace is a hypothesis.
; Source: evidence/stories260k-fit14-rtl/source-fetch-observer-order.lisp
; SHA-256: e6bc6a6249bd40f64f1f12776b6a449a535116d0fca41abe3a1a28a9bbb93173

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

; A single physical fetch can serve repeated uses of the same logical word.
; The observer must keep the first occurrence in instruction operand order.

(defun s260-first-read-occurrences (reads seen)
  (if (endp reads)
      nil
    (if (member-equal (car reads) seen)
        (s260-first-read-occurrences (cdr reads) seen)
      (cons (car reads) (s260-first-read-occurrences (cdr reads) (cons (car reads) seen))))))

(defthmd s260-first-read-occurrences-omit-the-previously-seen
  (implies (member-equal event seen)
           (not (member-equal event (s260-first-read-occurrences reads seen))))
  :hints (("Goal" :induct (s260-first-read-occurrences reads seen)
           :in-theory (union-theories '(s260-first-read-occurrences member-equal endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-retaining-first-occurrences-of-reads-satisfies-the-reference-matcher
  (acl2::tp-v2-match-reads reads (s260-first-read-occurrences reads seen) seen)
  :hints (("Goal" :induct (s260-first-read-occurrences reads seen)
           :expand ((:free (xs) (acl2::tp-v2-match-reads reads xs seen)))
           :in-theory (union-theories '(acl2::tp-v2-match-reads s260-first-read-occurrences
                         s260-first-read-occurrences-omit-the-previously-seen
                         member-equal endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use ((:instance s260-first-read-occurrences-omit-the-previously-seen
                   (reads (cdr reads)) (event (car reads))))
           :expand ((acl2::tp-v2-match-reads reads (s260-first-read-occurrences (cdr reads) seen) seen)
                    (acl2::tp-v2-match-reads reads nil seen)

                    (member-equal (car reads) (s260-first-read-occurrences (cdr reads) seen)))
           :in-theory (union-theories '(endp atom s260-first-read-occurrences)
                                      (theory 'minimal-theory)))))

(defun s260-read-rows-at-each-role (roles rows)
  (if (endp roles)
      nil
    (let ((row (assoc-eq (car roles) rows)))
      (if row
          (cons row (s260-read-rows-at-each-role (cdr roles) rows))
        (s260-read-rows-at-each-role (cdr roles) rows)))))

(defthmd s260-lookup-missing-if-the-read-bank-is-absent
  (implies (not (member-equal bank (strip-cars rows)))
           (not (assoc-equal bank rows)))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(assoc-equal strip-cars member-equal len endp atom
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-bank-of-a-read-row-is-present
  (implies (member-equal row rows)
           (member-equal (car row) (strip-cars rows)))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(strip-cars member-equal len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-removing-one-fetched-row-removes-its-bank-and-leaves-the-others
  (implies (and (consp row) (no-duplicatesp-equal (strip-cars rows)) (member-equal row rows))
           (equal (assoc-equal bank (remove1-equal row rows))
                  (if (equal bank (car row)) nil (assoc-equal bank rows))))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(assoc-equal strip-cars member-equal len endp atom
                         no-duplicatesp-equal remove1-equal s260-lookup-missing-if-the-read-bank-is-absent
                         s260-bank-of-a-read-row-is-present
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-fetched-row-is-the-lookup-for-its-bank
  (implies (and (consp row) (no-duplicatesp-equal (strip-cars rows)) (member-equal row rows))
           (equal (assoc-equal (car row) rows) row))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(assoc-equal strip-cars member-equal len endp atom
                         no-duplicatesp-equal s260-lookup-missing-if-the-read-bank-is-absent
                         s260-bank-of-a-read-row-is-present
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defun s260-seen-sets-induct (reads left right)
  (if (endp reads)
      (list left right)
    (if (member-equal (car reads) left)
        (s260-seen-sets-induct (cdr reads) left right)
      (s260-seen-sets-induct (cdr reads) (cons (car reads) left) (cons (car reads) right)))))

(defthmd s260-fresh-read-list-depends-only-on-the-seen-set
  (implies (acl2::set-equiv left right)
           (equal (s260-first-read-occurrences reads left)
                  (s260-first-read-occurrences reads right)))
  :hints (("Goal" :induct (s260-seen-sets-induct reads left right)
           :in-theory (enable s260-first-read-occurrences))))

(defthmd s260-seen-set-ignores-the-order-of-two-new-reads
  (acl2::set-equiv (cons b (cons a seen)) (cons a (cons b seen)))
  :hints (("Goal" :in-theory (enable acl2::set-equiv subsetp-equal member-equal))))

(defthmd s260-seeing-two-reads-in-either-order-has-the-same-remaining-reads
  (equal (s260-first-read-occurrences reads (cons b (cons a seen)))
         (s260-first-read-occurrences reads (cons a (cons b seen))))
  :hints (("Goal" :use ((:instance s260-fresh-read-list-depends-only-on-the-seen-set
                          (left (cons b (cons a seen))) (right (cons a (cons b seen))))
                        s260-seen-set-ignores-the-order-of-two-new-reads)
           :in-theory (theory 'minimal-theory))))

(defthmd s260-role-lookup-keeps-its-bank
  (implies (assoc-equal bank rows) (equal (car (assoc-equal bank rows)) bank))
  :hints (("Goal" :induct (assoc-equal bank rows)
           :in-theory (union-theories '(assoc-equal endp atom) (theory 'minimal-theory)))))

(defun s260-remove-role-row-induct (roles rows seen)
  (if (endp roles)
      seen
    (let ((match (assoc-eq (car roles) rows)))
      (if (and match (not (member-equal match seen)))
          (list (s260-remove-role-row-induct (cdr roles) rows seen)
                (s260-remove-role-row-induct (cdr roles) rows (cons match seen)))
        (s260-remove-role-row-induct (cdr roles) rows seen)))))

(defthmd s260-marking-a-read-as-seen-is-equivalent-to-removing-it-from-the-role-lookup
  (implies (and (consp row) (no-duplicatesp-equal (strip-cars rows)) (member-equal row rows))
           (equal (s260-first-read-occurrences (s260-read-rows-at-each-role roles rows) (cons row seen))
                  (s260-first-read-occurrences (s260-read-rows-at-each-role roles (remove1-equal row rows)) seen)))
  :hints (("Goal" :induct (s260-remove-role-row-induct roles rows seen)
           :in-theory (union-theories '(s260-read-rows-at-each-role s260-first-read-occurrences
                         member-equal endp atom s260-remove-role-row-induct
                         s260-role-lookup-keeps-its-bank
                         s260-seeing-two-reads-in-either-order-has-the-same-remaining-reads
                         s260-removing-one-fetched-row-removes-its-bank-and-leaves-the-others
                         s260-a-fetched-row-is-the-lookup-for-its-bank car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-fetch-lookup-selects-a-pair-in-the-rows
  (implies (and (alistp rows) (assoc-equal key rows))
           (and (consp (assoc-equal key rows)) (member-equal (assoc-equal key rows) rows)))
  :hints (("Goal" :induct (assoc-equal key rows)
           :in-theory (union-theories '(assoc-equal alistp member-equal endp atom
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-strip-cars-of-removing-the-unique-fetched-row
  (implies (and (no-duplicatesp-equal (strip-cars rows)) (member-equal row rows))
           (equal (strip-cars (remove1-equal row rows))
                  (remove1-equal (car row) (strip-cars rows))))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(no-duplicatesp-equal strip-cars remove1-equal
                         s260-bank-of-a-read-row-is-present member-equal len endp atom
                         car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-a-present-read-bank-has-a-row
  (implies (alistp rows)
           (iff (assoc-equal bank rows) (member-equal bank (strip-cars rows))))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(alistp assoc-equal strip-cars member-equal len endp atom
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-fetch-remaining-banks-occur-in-the-remaining-roles
  (implies (and (no-duplicatesp-equal banks) (subsetp-equal banks (cons role roles)))
           (subsetp-equal (remove1-equal role banks) roles))
  :hints (("Goal" :induct (len banks)
           :in-theory (enable no-duplicatesp-equal remove1-equal subsetp-equal member-equal))))

(defthmd s260-removing-a-fetched-row-preserves-alistp
  (implies (alistp rows) (alistp (remove1-equal row rows)))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(remove1-equal alistp len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-removing-never-adds-a-member
  (implies (member-equal event (remove1-equal item values))
           (member-equal event values))
  :hints (("Goal" :induct (len values)
           :in-theory (union-theories '(remove1-equal member-equal len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-removing-a-bank-preserves-distinctness
  (implies (no-duplicatesp-equal banks)
           (no-duplicatesp-equal (remove1-equal row banks)))
  :hints (("Goal" :induct (len banks)
           :in-theory (enable remove1-equal no-duplicatesp-equal member-equal
                              s260-removing-never-adds-a-member))))

(defthmd s260-removing-an-absent-member-keeps-the-list
  (implies (and (true-listp values) (not (member-equal item values)))
           (equal (remove1-equal item values) values))
  :hints (("Goal" :induct (len values)
           :in-theory (union-theories '(remove1-equal member-equal len true-listp endp atom car-cdr-elim)
                                      (theory 'minimal-theory)))))

(defthmd s260-removing-one-role-preserves-physical-read-coverage
  (b* ((row (assoc-equal role rows))
       (remaining (if row (remove1-equal row rows) rows)))
    (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                  (subsetp-equal (strip-cars rows) (cons role roles)))
             (and (alistp remaining)
                  (no-duplicatesp-equal (strip-cars remaining))
                  (subsetp-equal (strip-cars remaining) roles))))
  :hints (("Goal"
           :use ((:instance s260-strip-cars-of-removing-the-unique-fetched-row
                   (row (assoc-equal role rows)))
                 (:instance s260-fetch-remaining-banks-occur-in-the-remaining-roles
                   (banks (strip-cars rows))))
           :in-theory (enable s260-fetch-lookup-selects-a-pair-in-the-rows
                              s260-role-lookup-keeps-its-bank
                              s260-a-present-read-bank-has-a-row
                              s260-removing-a-fetched-row-preserves-alistp
                              s260-removing-a-bank-preserves-distinctness
                              s260-removing-an-absent-member-keeps-the-list)
           :do-not-induct t)))

(defthmd s260-no-read-rows-are-covered-by-an-empty-role-list
  (implies (and (alistp rows) (subsetp-equal (strip-cars rows) nil))
           (not (consp rows)))
  :hints (("Goal" :in-theory (enable alistp subsetp-equal strip-cars member-equal))))

(defthmd s260-dropping-the-first-role-preserves-physical-read-coverage
  (b* ((row (assoc-equal (car roles) rows))
       (remaining (if row (remove1-equal row rows) rows)))
    (implies (and (consp roles) (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                  (subsetp-equal (strip-cars rows) roles))
             (and (alistp remaining)
                  (no-duplicatesp-equal (strip-cars remaining))
                  (subsetp-equal (strip-cars remaining) (cdr roles)))))
  :hints (("Goal" :use ((:instance s260-removing-one-role-preserves-physical-read-coverage
                         (role (car roles)) (roles (cdr roles))))
           :in-theory (union-theories '(car-cdr-elim) (theory 'minimal-theory)))))

(defthmd s260-observer-orders-read-rows-by-first-use
  (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) roles))
           (equal (s260-reorder-source-reads roles rows)
                  (s260-first-read-occurrences (s260-read-rows-at-each-role roles rows) nil)))
  :hints (("Goal" :induct (s260-reorder-source-reads roles rows)
           :in-theory (union-theories '(s260-reorder-source-reads s260-first-read-occurrences
                         s260-read-rows-at-each-role s260-fetch-lookup-selects-a-pair-in-the-rows
                         s260-dropping-the-first-role-preserves-physical-read-coverage
                         s260-marking-a-read-as-seen-is-equivalent-to-removing-it-from-the-role-lookup
                         s260-no-read-rows-are-covered-by-an-empty-role-list
                         alistp member-equal (:e member-equal) endp atom car-cons cdr-cons
                         car-cdr-elim subsetp-equal strip-cars)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use (s260-dropping-the-first-role-preserves-physical-read-coverage))
          ("Subgoal *1/2" :use (s260-dropping-the-first-role-preserves-physical-read-coverage))
          ("Subgoal *1/3" :use (s260-dropping-the-first-role-preserves-physical-read-coverage))))

; A well-formed row has a unique bank determined by its logical address.

(defund s260-observed-read-bank-for-address (addr)
  (if (and (eq (car addr) :rom) (eq (cadr addr) :exp))
      :exp
    (s14-read-bank addr)))

(defund s260-observed-read-row-p (row)
  (let ((bank (car row)) (addr (cadr row)))
    (and (consp addr) (eq bank (s260-observed-read-bank-for-address addr))
         (not (eq bank :unobserved-enable))
         (equal row (list bank addr (caddr row))))))

(defun s260-observed-read-rows-p (rows)
  (if (endp rows)
      t
    (and (s260-observed-read-row-p (car rows))
         (s260-observed-read-rows-p (cdr rows)))))

(defund s260-read-row-event (row owner)
  (list :read owner (cadr row) (caddr row)))

(defthmd s260-typed-read-rows-produce-their-read-events
  (implies (s260-observed-read-row-p row)
           (equal (s260-effect-rows :read owner (cons row rows))
                  (cons (s260-read-row-event row owner) (s260-effect-rows :read owner rows))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-effect-rows s260-observed-read-row-p s260-read-row-event
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-two-typed-read-rows-with-the-same-event-are-the-same-row
  (implies (and (s260-observed-read-row-p a) (s260-observed-read-row-p b))
           (equal (equal (s260-read-row-event a owner) (s260-read-row-event b owner))
                  (equal a b)))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-observed-read-row-p s260-read-row-event
                         cons-equal car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-typed-read-events-unroll
  (implies (s260-observed-read-rows-p rows)
           (equal (s260-effect-rows :read owner rows)
                  (if (consp rows)
                      (cons (s260-read-row-event (car rows) owner)
                            (s260-effect-rows :read owner (cdr rows)))
                    nil)))
  :hints (("Goal" :expand ((s260-observed-read-rows-p rows) (s260-effect-rows :read owner rows))
           :in-theory (union-theories '(s260-observed-read-row-p s260-read-row-event
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-previously-seen-read-event-identifies-its-typed-row
  (implies (and (s260-observed-read-rows-p rows) (s260-observed-read-row-p row))
           (iff (member-equal (s260-read-row-event row owner) (s260-effect-rows :read owner rows))
                (member-equal row rows)))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(len member-equal s260-observed-read-rows-p
                         s260-typed-read-rows-produce-their-read-events
                         s260-two-typed-read-rows-with-the-same-event-are-the-same-row
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use (s260-typed-read-events-unroll))
          ("Subgoal *1/2" :use (s260-typed-read-events-unroll))))

(defthmd s260-distinct-read-rows-and-distinct-read-events-agree
  (implies (and (s260-observed-read-rows-p rows) (s260-observed-read-rows-p seen))
           (equal (s260-effect-rows :read owner (s260-first-read-occurrences rows seen))
                  (s260-first-read-occurrences (s260-effect-rows :read owner rows)
                                               (s260-effect-rows :read owner seen))))
  :hints (("Goal" :induct (s260-first-read-occurrences rows seen)
           :in-theory (union-theories '(s260-first-read-occurrences s260-observed-read-rows-p
                         s260-typed-read-rows-produce-their-read-events
                         s260-previously-seen-read-event-identifies-its-typed-row
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use (s260-typed-read-events-unroll)
           :expand ((s260-effect-rows :read owner nil)))
          ("Subgoal *1/2" :use (s260-typed-read-events-unroll))
          ("Subgoal *1/3" :use (s260-typed-read-events-unroll))))

(defthmd s260-members-of-well-formed-read-rows-are-well-formed
  (implies (and (s260-observed-read-rows-p rows) (member-equal row rows))
           (s260-observed-read-row-p row))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(len member-equal s260-observed-read-rows-p
                                        endp atom)
                                      (theory 'minimal-theory)))))

(defthmd s260-reading-a-role-preserves-the-shape-of-its-row
  (implies (and (alistp rows) (s260-observed-read-rows-p rows))
           (s260-observed-read-rows-p (s260-read-rows-at-each-role roles rows)))
  :hints (("Goal" :induct (s260-read-rows-at-each-role roles rows)
           :in-theory (union-theories '(s260-read-rows-at-each-role s260-observed-read-rows-p
                         s260-fetch-lookup-selects-a-pair-in-the-rows
                         s260-members-of-well-formed-read-rows-are-well-formed
                         endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-events-of-read-rows-form-a-read-batch
  (implies (s260-observed-read-rows-p rows)
           (acl2::tp-v2-read-batch-p (s260-effect-rows :read owner rows)))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(len s260-observed-read-rows-p acl2::tp-v2-read-batch-p
                                        s260-read-row-event car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1" :use (s260-typed-read-events-unroll))
          ("Subgoal *1/2" :use (s260-typed-read-events-unroll))))

(defthmd s260-ordered-physical-read-rows-satisfy-the-v2-read-rule
  (implies (and (alistp rows) (s260-observed-read-rows-p rows)
                (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) roles)
                (equal expected (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))))
           (acl2::tp-v2-effects-okp expected
                                    (s260-effect-rows :read owner (s260-reorder-source-reads roles rows))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-observer-orders-read-rows-by-first-use
                 s260-reading-a-role-preserves-the-shape-of-its-row
                 (:instance s260-events-of-read-rows-form-a-read-batch
                   (rows (s260-read-rows-at-each-role roles rows)))
                 (:instance s260-distinct-read-rows-and-distinct-read-events-agree
                   (rows (s260-read-rows-at-each-role roles rows)) (seen nil))
                 (:instance s260-retaining-first-occurrences-of-reads-satisfies-the-reference-matcher
                   (reads (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))) (seen nil)))
           :expand ((s260-effect-rows :read owner nil))
           :in-theory (union-theories '(acl2::tp-v2-effects-okp (:e s260-observed-read-rows-p)
                                        (:e null) (:e endp) (:e consp))
                                      (theory 'minimal-theory)))))

; Relate the V2 read rule to the roles and rows of the actual observer.

(defun s260-checked-role-table-induction (pc rows instructions)
  (if (zp pc)
      (list rows instructions)
    (s260-checked-role-table-induction (1- pc) (cdr rows) (cdr instructions))))

(defthmd s260-at-a-checked-pc-the-observer-uses-the-reference-template-roles
  (b* ((inc (nth pc instructions)) (decoded (nth pc rows)))
    (implies (and (natp pc) (< pc (len instructions))
                  (s260-observed-role-check rows instructions))
             (and (equal (car decoded) (car inc))
                  (equal (cadr decoded)
                         (append (s260-reference-role-list (cddr inc))
                                 (case (car inc) (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))))
  :hints (("Goal" :induct (s260-checked-role-table-induction pc rows instructions)
           :in-theory (union-theories '(s260-observed-role-check s260-checked-role-table-induction nth len zp natp endp atom
                         (:e consp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-source-read-roles-follow-the-exact-program-instruction
  (b* ((ins (nth pc *s14-pc-insns*)) (decoded (nth pc *s260-mux-roles*)))
    (implies (and (natp pc) (< pc 104))
             (and (equal (car decoded) (car ins))
                  (equal (cadr decoded)
                         (append (s260-reference-role-list (cddr ins))
                                 (case (car ins) (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))))
  :hints (("Goal"
           :use (stories260k-rtl-observer-recovers-all-104-operand-orders-and-write-destinations-from-source-muxes
                 (:instance s260-at-a-checked-pc-the-observer-uses-the-reference-template-roles
                   (rows *s260-mux-roles*) (instructions *s14-pc-insns*)))
           :in-theory (union-theories '((:e len)) (theory 'minimal-theory)))))
