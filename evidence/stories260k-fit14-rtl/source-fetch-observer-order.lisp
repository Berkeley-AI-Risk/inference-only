(in-package "SV")

(include-book "source-running-retirement-records" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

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
  (b* ((ins (s260-address-instruction pc)) (decoded (nth pc *s260-mux-roles*)))
    (implies (and (natp pc) (< pc 104))
             (and (equal (car decoded) (car ins))
                  (equal (cadr decoded)
                         (append (s260-reference-role-list (cddr ins))
                                 (case (car ins) (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))))
  :hints (("Goal"
           :use (stories260k-rtl-observer-recovers-all-104-operand-orders-and-write-destinations-from-source-muxes
                 (:instance s260-at-a-checked-pc-the-observer-uses-the-reference-template-roles
                   (rows *s260-mux-roles*) (instructions *s14-pc-insns*)))
           :in-theory (union-theories '(s260-address-instruction (:e len)) (theory 'minimal-theory)))))

(defthmd s260-appending-no-effects-keeps-effect-rows
  (equal (append (s260-effect-rows kind owner rows) nil) (s260-effect-rows kind owner rows))
  :hints (("Goal" :induct (len rows)
           :in-theory (union-theories '(s260-effect-rows binary-append len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthmd s260-read-only-source-edge-contains-exactly-the-ordered-fetch-rows
  (b* ((pc (s260-core-pin "pc" pre))
       (roles (cadr (and (natp pc) (nth pc *s260-mux-roles*))))
       (rows (s260-source-access-rows nil pre post))
       (reads (s260-reorder-source-reads roles rows))
       (tx (s260-pin-word (s260-pin "uart_tx" post) 1 nil)))
    (implies (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (not (s260-issued-computation pre post))
                  (not (s260-source-access-rows t pre post))
                  (not (s260-tape-row t pre post)))
             (equal (mv-nth 0 (s260-observe-source-edge pre post edge ghost))
                    (list (list (cons :uart-tx tx)) (s260-effect-rows :read (car ghost) reads)))))
  :hints (("Goal" :do-not '(preprocess)
           :in-theory (union-theories '(s260-observe-source-edge s260-issue-events s260-effect-rows s260-appending-no-effects-keeps-effect-rows
                         (:e len) (:e unary--) (:e binary-+) (:e booleanp) (:e take) (:e equal)
                         (:e zp) (:e eql) (:e endp) (:e consp) binary-append mv-nth
                         car-cons cdr-cons endp atom)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-read-only-observer-edge-matches-v2-with-complete-source-reads
  (b* ((pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
       (post (mv-nth 2 (s260-instrumented-rise prior pins fixed)))
       (pc (s260-core-pin "pc" pre))
       (roles (cadr (and (natp pc) (nth pc *s260-mux-roles*))))
       (rows (s260-source-access-rows nil pre post))
       (owner (car ghost))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost)))
       ((mv next expected commit) (acl2::tp-cycle pins edge rom ref)))
    (implies (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (not (s260-issued-computation pre post))
                  (not (s260-source-access-rows t pre post))
                  (not (s260-tape-row t pre post))
                  (not commit)
                  (equal (s260-pin-word (s260-pin "uart_tx" post) 1 nil)
                         (acl2::tp-tx-pin (acl2::tp-get :tx next)))
                  (alistp rows) (s260-observed-read-rows-p rows)
                  (no-duplicatesp-equal (strip-cars rows))
                  (subsetp-equal (strip-cars rows) roles)
                  (equal expected (s260-effect-rows :read owner (s260-read-rows-at-each-role roles rows))))
             (acl2::tp-v2-matches (list pins) (list record) edge rom ref)))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-read-only-source-edge-contains-exactly-the-ordered-fetch-rows
                   (pre (mv-nth 1 (s260-instrumented-rise prior pins fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior pins fixed))))
                 (:instance s260-ordered-physical-read-rows-satisfy-the-v2-read-rule
                   (expected (mv-nth 1 (acl2::tp-cycle pins edge rom ref)))
                   (owner (car ghost))
                   (roles (cadr (and (natp (s260-core-pin "pc" (mv-nth 1 (s260-instrumented-rise prior pins fixed))))
                                     (nth (s260-core-pin "pc" (mv-nth 1 (s260-instrumented-rise prior pins fixed))) *s260-mux-roles*))))
                   (rows (s260-source-access-rows nil (mv-nth 1 (s260-instrumented-rise prior pins fixed))
                                                     (mv-nth 2 (s260-instrumented-rise prior pins fixed))))))
           :in-theory (union-theories '(acl2::tp-v2-matches true-listp len (:e len) (:e binary-+)
                         (:e equal) (:e consp) endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)

; On either fetch age, independent source controls suppress non-read effects.

(defun s260-local-write-enable-paths (banks)
  (if (endp banks)
      nil
    (let* ((bank (caar banks)) (write (caddar banks)))
      (if (and write (not (member-eq bank '(:kc :vc))))
          (cons (cons "core" write) (s260-local-write-enable-paths (cdr banks)))
        (s260-local-write-enable-paths (cdr banks))))))

(defconst *s260-fetch-quiet-paths*
  (append '("done" ("core" . "store") ("core" . "issue") ("tape_ram" . "CEA")
            ("core" "divider" . "request_valid_i") ("core" "root" . "request_valid_i"))
          (s260-local-write-enable-paths *s14-model-banks*)
          (s260-all-bank-ports '("CEA"))))

(defund s260-at-fetch-the-source-disables-writes-and-issues (age)
  (s260-exact-integer-ports-p *s260-fetch-quiet-paths* (s260-instrumented-ports)
    (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age))
    (repeat (len *s260-fetch-quiet-paths*) 0)))

(defthmd s260-fetch-ages-disable-source-write-and-issue-enables
  (implies (member-equal age '(0 1))
           (s260-at-fetch-the-source-disables-writes-and-issues age))
  :hints (("Goal" :in-theory (union-theories '(member-equal (:e s260-at-fetch-the-source-disables-writes-and-issues))
                                           (theory 'minimal-theory)))))

(defthmd s260-released-clock-at-fetch-has-no-write-or-issue-enables
  (b* (((mv & pre &) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (s260-busy-age-state-is-cropped prior)
                  (member-equal age '(0 1))
                  (equal (s260-port-values *s260-busy-age-ports* pre) (list 1 age)))
             (s260-zero-pins-p *s260-fetch-quiet-paths* pre)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-released-edge-can-read-cropped-busy-and-age-directly-from-the-saved-keys
                 s260-fetch-ages-disable-source-write-and-issue-enables
                 s260-busy-and-age-keys-are-unchanged-by-driving-released-pins
                 (:instance s260-driving-released-low-clock (before prior))
                 (:instance s260-the-busy-age-sample-values-supply-the-interior-clock-bindings
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-exact-integer-ports-denote
                   (paths *s260-fetch-quiet-paths*) (table (s260-instrumented-ports))
                   (bindings (append '(("clk" . 0) ("rst_n" . 1)) (s260-busy-core-at-age age)))
                   (words (repeat (len *s260-fetch-quiet-paths*) 0))
                   (env (s260-driving-env prior 0 1 rx fixed)))
                 (:instance s260-zero-words-imply-quiet
                   (paths *s260-fetch-quiet-paths*)
                   (sample (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))))
           :in-theory (union-theories '(s260-instrumented-rise s260-busy-age-state-is-cropped
                         s260-at-fetch-the-source-disables-writes-and-issues s260-identity-bindings-append
                         member-equal (:e true-listp) (:e natp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defund s260-fetch-quiet-path-p (path)
  (member-equal path *s260-fetch-quiet-paths*))

(defund s260-fetch-quiet-paths-p (paths)
  (subsetp-equal paths *s260-fetch-quiet-paths*))

(defthmd s260-fetch-quiet-path-has-zero
  (implies (and (s260-fetch-quiet-path-p path) (s260-zero-pins-p *s260-fetch-quiet-paths* pre))
           (equal (s260-pin path pre) 0))
  :hints (("Goal" :use ((:instance s260-pin-in-quiet-set (paths *s260-fetch-quiet-paths*) (sample pre)))
           :in-theory (enable s260-fetch-quiet-path-p))))

(defthmd s260-fetch-quiet-path-group-has-zeros
  (implies (and (s260-fetch-quiet-paths-p paths) (s260-zero-pins-p *s260-fetch-quiet-paths* pre))
           (equal (s260-port-values paths pre) (repeat (len paths) 0)))
  :hints (("Goal" :use ((:instance s260-zero-sublist (all *s260-fetch-quiet-paths*)))
           :in-theory (enable s260-fetch-quiet-paths-p))))

(deftheory s260-fetch-quiet-observer-theory
  (union-theories '(s260-fetch-quiet-path-has-zero s260-fetch-quiet-path-group-has-zeros
                     (:e s260-fetch-quiet-path-p) (:e s260-fetch-quiet-paths-p))
                  (theory 's260-observer-low-theory)))

(defthmd s260-disabled-fetch-local-writes-have-no-rows
  (implies (s260-zero-pins-p *s260-fetch-quiet-paths* pre)
           (not (s260-local-bank-rows *s14-model-banks* t pre post)))
  :hints (("Goal" :do-not-induct t
           :in-theory (union-theories '(s260-local-bank-rows s260-quiet-scalar-store (:e nth))
                                      (theory 's260-fetch-quiet-observer-theory)))))

(defthmd s260-disabled-fetch-cache-writes-have-no-rows
  (implies (and (s260-zero-pins-p *s260-fetch-quiet-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (bitp half))
           (not (s260-kv-half-row bank unit half t pre post)))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 1))
           :in-theory (union-theories '(s260-kv-half-row bitp member-equal)
                                      (theory 's260-fetch-quiet-observer-theory)))))

(defthmd s260-disabled-fetch-writes-have-no-observed-writes
  (implies (s260-zero-pins-p *s260-fetch-quiet-paths* pre)
           (and (not (s260-tape-row t pre post))
                (not (s260-source-access-rows t pre post))))
  :hints (("Goal" :use (s260-disabled-fetch-local-writes-have-no-rows)
           :in-theory (union-theories '(s260-source-access-rows s260-tape-row
                                        s260-disabled-fetch-cache-writes-have-no-rows
                                        (:e bitp) (:e member-equal))
                                      (theory 's260-fetch-quiet-observer-theory)))))

(defthmd s260-disabled-fetch-issue-has-no-observed-computation
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx)
                  (s260-engine-busy-ports-are-binary prior fixed)
                  (s260-zero-pins-p *s260-fetch-quiet-paths* pre))
             (not (s260-issued-computation pre post))))
  :hints (("Goal" :do-not '(preprocess)
           :use ((:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request
                   (engine :root))
                 (:instance s260-an-engine-cannot-launch-on-a-released-clock-without-its-request
                   (engine :divider)))
           :in-theory (union-theories '(s260-issued-computation s260-engine-pin
                         s260-engine-busy-ports-are-binary (:e s260-arithmetic-prefix))
                                      (theory 's260-fetch-quiet-observer-theory)))))

(defthmd s260-aligned-source-fetch-cannot-write-issue-or-commit
  (b* (((mv & pre post) (s260-instrumented-rise prior (list 1 rx) fixed)))
    (implies (and (bitp rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (member-equal (acl2::tp-get :age s) '(0 1))
                  (s260-busy-age-state-is-cropped prior)
                  (s260-engine-busy-ports-are-binary prior fixed))
             (and (equal (s260-pin "done" pre) 0)
                  (not (s260-issued-computation pre post))
                  (not (s260-tape-row t pre post))
                  (not (s260-source-access-rows t pre post)))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-middle-clock-samples-the-live-reference-age
                 (:instance s260-released-clock-at-fetch-has-no-write-or-issue-enables
                   (age (acl2::tp-get :age s)))
                 (:instance s260-fetch-quiet-path-has-zero (path "done")
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 (:instance s260-disabled-fetch-writes-have-no-observed-writes
                   (pre (mv-nth 1 (s260-instrumented-rise prior (list 1 rx) fixed)))
                   (post (mv-nth 2 (s260-instrumented-rise prior (list 1 rx) fixed))))
                 s260-disabled-fetch-issue-has-no-observed-computation)
           :in-theory (union-theories '((:e s260-fetch-quiet-path-p))
                                      (theory 'minimal-theory)))))

(defthmd s260-aligned-fetch-has-no-nonread-effects-in-either-machine
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       ((mv next effects commit) (acl2::tp-cycle p edge rom s)))
    (implies (and (bitp rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (not (s260-reference-cancel-p s))
                  (member-equal (acl2::tp-get :age s) '(0 1))
                  (s260-busy-age-state-is-cropped prior)
                  (s260-engine-busy-ports-are-binary prior fixed))
             (and (equal (s260-pin "rst_n" pre) 1)
                  (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "done" pre) 0)
                  (not (s260-issued-computation pre post))
                  (not (s260-tape-row t pre post))
                  (not (s260-source-access-rows t pre post))
                  (not commit)
                  (not (acl2::tp-get :tx next))
                  (equal effects
                         (s260-transaction-effects (acl2::m5d-inflight rom s)
                                                  (acl2::tp-get :age s)
                                                  (acl2::tp-get :owner s))))))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-source-fetch-cannot-write-issue-or-commit
                 stories260k-rtl-on-any-fault-free-running-clock-the-measured-done-is-exactly-the-reference-commit
                 s260-reference-enqueues-no-bytes-before-commit
                 s260-running-reference-effects-and-storage
                 (:instance s260-running-reset-and-cancel-contacts (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "clear") (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "done") (pins (list 1 rx)))
                 (:instance s260-rst-pin-follows-input (pins (list 1 rx)))
                 (:instance s260-same-command-contact (path "rst_n") (pins (list 1 rx)))
                 (:instance s260-real-tape-write-busy-and-done-are-the-core-pins (pins (list 1 rx))))
           :in-theory (union-theories '(s260-core-matches-running-model s260-compute-edge-permitted-p
                         (:e s260-original-name-p) (:e equal) (:e bitp) car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(defthm stories260k-rtl-aligned-fetch-records-satisfy-v2-when-source-read-rows-match
  (b* ((p (list 1 rx))
       (service (mv-nth 1 (s260-service-rise prior p fixed)))
       ((mv & pre post) (s260-instrumented-rise prior p fixed))
       (pc (s260-core-pin "pc" pre))
       (roles (cadr (and (natp pc) (nth pc *s260-mux-roles*))))
       (rows (s260-source-access-rows nil pre post))
       (record (mv-nth 0 (s260-observe-source-edge pre post edge ghost)))
       (expected (s260-transaction-effects (acl2::m5d-inflight rom s)
                                          (acl2::tp-get :age s)
                                          (acl2::tp-get :owner s))))
    (implies (and (bitp rx)
                  (s260-core-matches-running-model prior fixed s rom)
                  (s260-compute-edge-permitted-p service)
                  (not (s260-reference-cancel-p s))
                  (member-equal (acl2::tp-get :age s) '(0 1))
                  (s260-busy-age-state-is-cropped prior)
                  (s260-engine-busy-ports-are-binary prior fixed)
                  (equal (s260-pin "uart_tx" post) 1)
                  (equal (car ghost) (acl2::tp-get :owner s))
                  (alistp rows) (s260-observed-read-rows-p rows)
                  (no-duplicatesp-equal (strip-cars rows))
                  (subsetp-equal (strip-cars rows) roles)
                  (equal expected (s260-effect-rows :read (car ghost) (s260-read-rows-at-each-role roles rows))))
             (acl2::tp-v2-matches (list p) (list record) edge rom s)))
  :hints (("Goal" :do-not '(preprocess)
           :use (s260-aligned-fetch-has-no-nonread-effects-in-either-machine
                 (:instance stories260k-rtl-read-only-observer-edge-matches-v2-with-complete-source-reads
                   (pins (list 1 rx)) (ref s)))
           :in-theory (union-theories '((:e s260-pin-word) (:e acl2::tp-tx-pin))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
