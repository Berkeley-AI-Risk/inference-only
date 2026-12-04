(in-package "SV")

(include-book "native-fetch-observer-routing"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-fetch-history-select-by-bank (positions banks)
  (if (endp positions)
      nil
    (let ((rest (s14-fetch-history-select-by-bank (cdr positions) banks)))
      (if (member-eq (caar positions) banks)
          (cons (cdar positions) rest)
        rest))))

(local
 (defthmd s14-fetch-history-assoc-exists-exactly-for-a-row-key
   (implies (alistp rows)
     (iff (assoc-equal bank rows) (member-equal bank (strip-cars rows))))
   :hints (("Goal" :induct (len rows)))))

(defthmd s14-fetch-history-row-selection-is-its-scheduled-bank-selection
  (implies (and (alistp rows)
                (subsetp-equal (strip-cars rows) banks)
                (subsetp-equal banks (strip-cars rows)))
    (equal (s14-fetch-history-read-arguments positions rows)
           (s14-fetch-history-select-by-bank positions banks)))
  :hints (("Goal" :induct (len positions)
           :in-theory (enable s14-fetch-history-assoc-exists-exactly-for-a-row-key))))

(defthmd s14-fetch-history-table-rows-have-the-scheduled-banks
  (b* ((age (nfix (acl2::tp-get :age ref)))
       (pc (nth 2 (m5d-vg-cursor-view prior)))
       (rows (s14-fetch-observer-table-rows pc age prior rx))
       (banks (s14-operand-fetch-banks-at-age pc age)))
    (implies (s14-fetch-qualified-observer-phase-p prior rx ref)
      (and (alistp rows)
           (subsetp-equal (strip-cars rows) banks)
           (subsetp-equal banks (strip-cars rows)))))
  :hints (("Goal"
           :use ((:instance s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
                            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nfix (acl2::tp-get :age ref))))
                 (:instance s14-fetch-all-390-addressed-cases-have-no-writes-and-exactly-one-physical-row-per-required-bank
                            (site (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                                           (nfix (acl2::tp-get :age ref)) prior rx))
                            (layer (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
                 (:instance s14-fetch-measured-read-addresses-name-the-selected-physical-banks
                            (locations (s14-fetch-table-ports
                              (s14-fetch-determined-site (nth 2 (m5d-vg-cursor-view prior))
                                (nfix (acl2::tp-get :age ref)) prior rx)
                              (s14-fetch-site-layer (m5d-vg-cursor-view prior))))
                            (pre (s14-public-native-pre prior 1 rx))
                            (post (s14-public-native-post prior 1 rx))))
           :in-theory (union-theories '(s14-fetch-qualified-observer-phase-p
                  s14-fetch-observer-table-rows s14-fetch-table-coverage-p s14-fetch-pinned-site-p
                  s14-fetch-site-layer s14-fetch-determined-site nth (:e zp) (:e binary-+) car-cons cdr-cons)
                (theory 'minimal-theory))
           :do-not '(preprocess) :do-not-induct t)))

(defun s14-fetch-history-argument-shape-p (roles args)
  (if (endp roles)
      (not args)
    (and (consp args)
         (iff (eq (s14-role-name (car roles)) :immediate) (eq (caar args) :immediate))
         (s14-fetch-history-argument-shape-p (cdr roles) (cdr args)))))

(defund s14-fetch-history-phase-arguments (age op args)
  (let ((indexed (member-eq op '(:embed :lut))))
    (s14-fetch-m1-memory-arguments
      (cond ((equal age 0) (if indexed (butlast args 1) args))
            ((and (equal age 1) indexed) (last args))
            (t nil)))))

(defthmd s14-fetch-history-reference-phase-is-the-original-argument-slice
  (equal (s14-fetch-m1-phase-arguments ref rom)
         (s14-fetch-history-phase-arguments
           (nfix (acl2::tp-get :age ref)) (car (s14-m1-effective-txn ref rom))
           (cadr (s14-m1-effective-txn ref rom))))
  :hints (("Goal" :in-theory (union-theories '(s14-fetch-history-phase-arguments
                                              s14-fetch-m1-phase-arguments)
                                            (theory 'minimal-theory)))))

(local
 (defthmd s14-fetch-history-take-one
   (equal (take 1 x) (list (car x)))
   :hints (("Goal" :in-theory (enable take) :do-not-induct t))))

(local
 (defun s14-fetch-history-schedule-events (pc)
   (declare (xargs :measure (nfix (- 104 (nfix pc)))))
   (if (and (natp pc) (< pc 104))
       (b* ((decode (nth pc *s14-native-observer-roles*))
            (op (car decode))
            (roles (cadr decode))
            (shape (acl2::packn-pos (list 's14-fetch-history-schedule-pc- pc)
                                    's14-fetch-history-schedule-events))
            (range (acl2::packn-pos (list 's14-fetch-history-schedule-below- (1+ pc))
                                    's14-fetch-history-schedule-events))
            (prev (acl2::packn-pos (list 's14-fetch-history-schedule-below- pc)
                                   's14-fetch-history-schedule-events)))
         (list* `(local
                   (defthm ,shape
                     (implies (s14-fetch-history-argument-shape-p ',roles args)
                       (and (equal (s14-fetch-history-select-by-bank
                                     (s14-fetch-history-positions ',roles args)
                                     ',(s14-operand-fetch-banks-at-age pc 0))
                                   (s14-fetch-history-phase-arguments 0 ,op args))
                            (equal (s14-fetch-history-select-by-bank
                                     (s14-fetch-history-positions ',roles args)
                                     ',(s14-operand-fetch-banks-at-age pc 1))
                                   (s14-fetch-history-phase-arguments 1 ,op args))))
                     :hints (("Goal" :in-theory
                              (union-theories '(s14-fetch-history-argument-shape-p
                                 s14-fetch-history-select-by-bank s14-fetch-history-positions
                                 s14-fetch-history-phase-arguments s14-fetch-m1-memory-arguments
                                 last butlast len take max nthcdr acons s14-role-name member-equal natp
                                 s14-fetch-history-take-one
                                 (:e member-equal) (:e equal) (:e endp) (:e car) (:e cdr)
                                 (:e consp) (:e binary-+) (:e binary-*) (:e unary--) (:e nfix) (:e <) (:e zp) car-cons cdr-cons)
                                (theory 'minimal-theory)) :do-not-induct t))
                     :rule-classes nil))
                `(local
                   (defthm ,range
                     (let ((decode (nth pc *s14-native-observer-roles*)))
                       (implies (and (natp pc) (< pc ,(1+ pc))
                                     (s14-fetch-history-argument-shape-p (cadr decode) args)
                                     (or (equal age 0) (equal age 1)))
                         (equal (s14-fetch-history-select-by-bank
                                   (s14-fetch-history-positions (cadr decode) args)
                                   (s14-operand-fetch-banks-at-age pc age))
                                (s14-fetch-history-phase-arguments age (car decode) args))))
                     :hints (("Goal" :cases ((equal pc ,pc) (equal age 0))
                              :use ,(if (zp pc) (list shape) (list shape prev))
                              :in-theory (union-theories
                                '((:e nth) (:e s14-operand-fetch-banks-at-age)
                                  (:e equal) (:e natp) (:e car) (:e cdr) natp)
                                (theory 'minimal-theory))
                              :do-not-induct t))
                     :rule-classes nil))
                (s14-fetch-history-schedule-events (1+ pc))))
     nil)))

(make-event (cons 'progn (s14-fetch-history-schedule-events 0)))

(defthmd s14-fetch-history-all-104-sites-select-the-original-phase-argument-positions
  (let ((decode (nth pc *s14-native-observer-roles*)))
    (implies (and (natp pc) (< pc 104)
                  (s14-fetch-history-argument-shape-p (cadr decode) args)
                  (or (equal age 0) (equal age 1)))
       (equal (s14-fetch-history-select-by-bank
                 (s14-fetch-history-positions (cadr decode) args)
                 (s14-operand-fetch-banks-at-age pc age))
              (s14-fetch-history-phase-arguments age (car decode) args))))
  :hints (("Goal" :use s14-fetch-history-schedule-below-104
                   :in-theory (theory 'minimal-theory))))
