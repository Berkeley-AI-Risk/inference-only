(in-package "SV")
(include-book "ordered-observer" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
; Each real live bank supplies one address and one captured value. Repeated
; operand roles may share a sampled row on that edge. The ordering algorithm
; exposes additional rows, including rows unrelated to the decoded instruction.
(defun s14-native-row-read-event (row owner)
  (list :read owner (nth 2 row) (nth 3 row)))
(defun s14-read-operand-events (roles rows owner)
  (if (endp roles) nil
    (let ((row (assoc-eq (s14-role-name (car roles)) rows)))
      (if row (cons (s14-native-row-read-event row owner) (s14-read-operand-events (cdr roles) rows owner))
        (s14-read-operand-events (cdr roles) rows owner)))))
(defun s14-remove-observed-rows (rows seen owner)
  (if (endp rows) nil
    (if (member-equal (s14-native-row-read-event (car rows) owner) seen)
        (s14-remove-observed-rows (cdr rows) seen owner)
      (cons (car rows) (s14-remove-observed-rows (cdr rows) seen owner)))))
(defun s14-unclaimed-read-rows (roles remaining)
  (if (endp roles) remaining
    (let* ((row (assoc-eq (s14-role-name (car roles)) remaining))
           (rest (if row (remove1-equal row remaining) remaining)))
      (s14-unclaimed-read-rows (cdr roles) rest))))
(defthm s14-key-absent-from-row-list
  (implies (not (member-equal key (strip-cars rows)))
           (not (assoc-equal key rows))))
(defthm s14-observed-rows-cannot-create-a-bank
  (implies (and (alistp rows) (not (assoc-equal key rows)))
           (not (assoc-equal key (s14-remove-observed-rows rows seen owner))))
  :hints (("Goal" :induct (s14-remove-observed-rows rows seen owner))))
(defthm s14-physical-bank-after-omitting-seen
  (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows)))
           (equal (assoc-equal key (s14-remove-observed-rows rows seen owner))
                  (let ((row (assoc-equal key rows)))
                    (and row (not (member-equal (s14-native-row-read-event row owner) seen)) row))))
  :hints (("Goal" :induct (s14-remove-observed-rows rows seen owner)
           :in-theory (disable s14-native-row-read-event))))
(defthm s14-native-event-membership
  (implies (member-equal row rows)
           (member-equal (s14-native-row-read-event row owner) (s14-lane-events :read owner rows)))
  :hints (("Goal" :induct (len rows))))
(defthm s14-filtering-an-absent-event
  (implies (not (member-equal event (s14-lane-events :read owner rows)))
           (equal (s14-remove-observed-rows rows (cons event seen) owner)
                  (s14-remove-observed-rows rows seen owner)))
  :hints (("Goal" :induct (len rows))))
(defthm s14-remove-one-physical-fetch
  (implies (and (member-equal row rows)
                (no-duplicatesp-equal (s14-lane-events :read owner rows))
                (not (member-equal (s14-native-row-read-event row owner) seen)))
           (equal (remove1-equal row (s14-remove-observed-rows rows seen owner))
                  (s14-remove-observed-rows rows (cons (s14-native-row-read-event row owner) seen) owner)))
  :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-row-read-event))
          ("Subgoal *1/1" :use ((:instance s14-native-event-membership (rows (cdr rows)))) :in-theory (enable s14-native-row-read-event))))
(defthm s14-selected-bank-is-a-row
 (implies (assoc-equal key rows) (member-equal (assoc-equal key rows) rows)))
(defun s14-read-order-induction (roles rows owner seen)
  (if (endp roles) seen
    (let* ((row (assoc-eq (s14-role-name (car roles)) rows)) (event (s14-native-row-read-event row owner)))
      (s14-read-order-induction (cdr roles) rows owner
        (if (and row (not (member-equal event seen))) (cons event seen) seen)))))
(defthm s14-enabled-row-records-one-read
 (equal (s14-lane-events :read owner (cons row rows))
        (cons (s14-native-row-read-event row owner) (s14-lane-events :read owner rows))))
(defthm s14-no-enabled-row-records-no-read
 (equal (s14-lane-events :read owner nil) nil))
(defthm s14-every-role-selected-native-read-is-an-m1-read
 (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
               (no-duplicatesp-equal (s14-lane-events :read owner rows))
               (not (s14-unclaimed-read-rows roles (s14-remove-observed-rows rows seen owner))))
    (equal (s14-lane-events :read owner
             (s14-order-physical-reads roles (s14-remove-observed-rows rows seen owner)))
           (s14-first-reads (s14-read-operand-events roles rows owner) seen)))
 :hints (("Goal" :induct (s14-read-order-induction roles rows owner seen)
          :in-theory (e/d (s14-unclaimed-read-rows s14-read-operand-events s14-first-reads s14-order-physical-reads)
                           (s14-role-name s14-lane-events s14-native-row-read-event s14-remove-observed-rows assoc-equal no-duplicatesp-equal strip-cars remove1-equal member-equal)))))
(defthm s14-removing-no-seen-native-reads
 (equal (s14-remove-observed-rows rows nil owner) (list-fix rows)))
(defthm s14-operand-read-events-are-a-v2-batch
 (acl2::tp-v2-read-batch-p (s14-read-operand-events roles rows owner)))
(defthmd s14-ordered-enabled-native-lanes-satisfy-the-v2-operand-read-order
 (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
               (no-duplicatesp-equal (s14-lane-events :read owner rows))
               (not (s14-unclaimed-read-rows roles rows)))
          (acl2::tp-v2-effects-okp (s14-read-operand-events roles rows owner)
                                  (s14-lane-events :read owner (s14-order-physical-reads roles rows))))
 :hints (("Goal" :use ((:instance s14-every-role-selected-native-read-is-an-m1-read (seen nil))
                       (:instance s14-single-physical-fetch-per-identical-operand-satisfies-m1-v2
                          (expected (s14-read-operand-events roles rows owner))))
         :in-theory (disable s14-read-operand-events s14-native-row-read-event s14-lane-events s14-first-reads
                          s14-unclaimed-read-rows acl2::tp-v2-effects-okp s14-order-physical-reads))))

(assert-event
 (let ((rows '((:x 0 (:x 9) 88) (:ss 1 (:ss) 18))) (roles '(:ss :x :x)))
   (and (equal (s14-read-operand-events roles rows 17)
               '((:read 17 (:ss) 18) (:read 17 (:x 9) 88) (:read 17 (:x 9) 88)))
        (not (s14-unclaimed-read-rows roles rows))
        (acl2::tp-v2-effects-okp (s14-read-operand-events roles rows 17)
          (s14-lane-events :read 17 (s14-order-physical-reads roles rows)))
        (let ((unexpected (cons '(:q 4 (:q 2) 55) rows)))
          (and (s14-unclaimed-read-rows roles unexpected)
               (not (acl2::tp-v2-effects-okp (s14-read-operand-events roles rows 17)
                       (s14-lane-events :read 17 (s14-order-physical-reads roles unexpected)))))))))
