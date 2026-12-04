(in-package "SV")
(include-book "native-arithmetic-issue-inputs" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-native-operand-pack" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund s14-fast-age-two-payload (env)
  (s14-delivery-pack (svex-alist-eval (s14-fast-fitted-operands) env)))

(defthmd s14-fast-age-two-payload-has-the-declared-width
  (unsigned-byte-p acl2::*s14-fast-payload-width* (s14-fast-age-two-payload env))
  :hints (("Goal" :in-theory (e/d (s14-fast-age-two-payload s14-delivery-pack
                     s14-delivery-packed-field-layout s14-delivery-pack-bits
                     bitops::unsigned-byte-p-of-logapp)
                    (unsigned-byte-p logapp assoc-equal svex-alist-eval s14-fast-fitted-operands))
    :do-not-induct t)))

(local (defun s14-fast-value-record (fields values)
  (if (endp fields) nil
    (acons (caar fields) (loghead (cadar fields) (cdr (assoc-equal (caar fields) values)))
           (s14-fast-value-record (cdr fields) values)))))

(local (defthm s14-fast-layout-member-has-a-listed-key
  (implies (and (alistp fields) (member-equal field fields))
    (member-equal (car field) (strip-cars fields)))
  :hints (("Goal" :induct (len fields)
    :in-theory (enable alistp strip-cars member-equal)))))

(local (defthm s14-fast-lookup-of-a-unique-layout-field
  (implies (and (alistp fields) (member-equal field fields)
                (no-duplicatesp-equal (strip-cars fields)))
    (equal (assoc-equal (car field) fields) field))
  :hints (("Goal" :induct (len fields) :in-theory (enable alistp strip-cars member-equal))
          ("Subgoal *1/1" :use ((:instance s14-fast-layout-member-has-a-listed-key (fields (cdr fields))))))))

(local (defthmd s14-fast-width-is-second-field
  (equal (nth 1 record) (cadr record))
  :hints (("Goal" :expand ((nth 1 record) (nth 0 (cdr record)))
    :in-theory (union-theories '((:e zp) (:e binary-+)) (theory 'minimal-theory))))))

(local (defthmd s14-fast-offset-is-third-field
  (equal (nth 2 record) (caddr record))
  :hints (("Goal" :expand ((nth 2 record))
    :in-theory (union-theories '(s14-fast-width-is-second-field (:e zp) (:e binary-+))
                 (theory 'minimal-theory))))))

(local (defthmd s14-fast-reads-the-right-bits-of-one-field
  (implies (member-equal field (s14-delivery-packed-field-layout))
    (equal (loghead (cadr field) (logtail (caddr field) (s14-delivery-pack values)))
           (loghead (cadr field) (cdr (assoc-equal (car field) values)))))
  :hints (("Goal"
    :use ((:instance s14-native-fast-word-at-every-recorded-field-position (name (car field)))
          (:instance s14-fast-lookup-of-a-unique-layout-field
                     (fields (s14-delivery-packed-field-layout))))
    :in-theory (union-theories '(s14-fast-source-word (:e s14-delivery-packed-field-layout)
                   (:e alistp) (:e strip-cars) (:e no-duplicatesp-equal)
                   (:e member-equal) (:e assoc-equal) s14-fast-width-is-second-field
                   s14-fast-offset-is-third-field)
        (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-fast-decoding-a-packed-record-reads-its-entries
  (implies (subsetp-equal fields (s14-delivery-packed-field-layout))
    (equal (s14-fast-source-env fields (s14-delivery-pack values))
           (s14-fast-value-record fields values)))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) s14-fast-source-env s14-fast-value-record
                 subsetp-equal s14-fast-reads-the-right-bits-of-one-field endp car-cons cdr-cons
                 s14-fast-offset-is-third-field)
                 (theory 'minimal-theory))))))

(local (defun s14-fast-word-layout-p (fields)
  (if (endp fields) t
    (and (consp (car fields)) (svar-p (caar fields)) (natp (cadar fields))
         (s14-fast-word-layout-p (cdr fields))))))

(local (defthm s14-fast-record-ignores-a-field-outside-its-layout
  (implies (and (s14-fast-word-layout-p fields) (not (member-equal name (strip-cars fields))))
    (equal (s14-fast-value-record fields (cons (cons name value) values))
           (s14-fast-value-record fields values)))
  :hints (("Goal" :induct (len fields)
    :in-theory (enable s14-fast-word-layout-p s14-fast-value-record strip-cars member-equal assoc-equal)))))

(local (defthm s14-fast-recover-fields-of-an-evaluated-operand-record
  (implies (and (no-duplicatesp-equal (strip-cars fields))
                (s14-fast-word-layout-p fields))
    (equal (s14-fast-value-record fields (svex-alist-eval (s14-fast-binary-operand-subst fields) env))
           (svex-alist-eval (s14-fast-binary-operand-subst fields) env)))
  :hints (("Goal" :induct (s14-fast-binary-operand-subst fields)
    :in-theory (e/d (s14-fast-word-layout-p s14-fast-value-record
                     s14-fast-binary-operand-subst svex-alist-eval
                     s14-arithmetic-eval-binary-word)
                    (svex-eval s14-arithmetic-binary-word s14-arithmetic-source-word loghead))))))

(local (defthmd s14-native-picked-term-evaluation
  (implies (and (natp group) (< group (len terms)))
    (equal (svex-eval (nth group terms) env)
           (nth group (svexlist-eval terms env))))
  :hints (("Goal" :induct (nth group terms) :in-theory (enable nth svexlist-eval)))))

(defthmd s14-fitted-source-expressions-evaluate-the-routed-data
  (implies (and (natp group) (< group (len (nth pc *s14-fast-native-all-rows*))))
    (equal (svex-eval (s14-fitted-selected-source-expression pc group) env)
           (nth group (s14-fast-native-eval (nth pc *s14-fast-native-all-rows*)
                                           (s14-fast-age-two-payload env)))))
  :hints (("Goal"
    :use ((:instance s14-fast-decoding-a-packed-record-reads-its-entries
                       (fields (s14-delivery-packed-field-layout))
                       (values (svex-alist-eval (s14-fast-fitted-operands) env)))
          (:instance s14-fast-recover-fields-of-an-evaluated-operand-record
                       (fields (s14-delivery-packed-field-layout))))
    :in-theory (e/d (s14-fast-age-two-payload s14-fitted-selected-source-expression
                     s14-fast-fitted-operands s14-native-picked-term-evaluation s14-fast-native-eval
                     svex-rewrite-top-correct svex-eval-of-svex-subst)
                    (svex-eval svex-alist-eval s14-fast-binary-operand-subst
                     s14-delivery-pack s14-fast-source-env s14-fast-value-record
                     s14-fast-decoding-a-packed-record-reads-its-entries))
    :do-not-induct t)))

(defthmd s14-fitted-fast-source-expressions-evaluate-the-routed-data
  (implies (and (natp pc) (< pc 104))
    (equal (svex-eval (s14-fitted-selected-source-expression pc 0) env)
           (s14-traced-simple-d pc (s14-fast-age-two-payload env))))
  :hints (("Goal" :use ((:instance s14-fitted-source-expressions-evaluate-the-routed-data (group 0)))
    :in-theory (e/d (s14-traced-simple-d)
                    (s14-fitted-selected-source-expression s14-fast-native-eval
                     s14-fast-age-two-payload svex-eval))
    :do-not-induct t)))
