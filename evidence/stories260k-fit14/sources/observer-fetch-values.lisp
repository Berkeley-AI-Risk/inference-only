(in-package "SV")
(include-book "observer-fetch-schedule" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "observer-address-identities" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
; All enabled rows are formed from the actual pre-edge read/address pins and
; the post-edge output word. The original cell-image agreement is a
; pre-clock data invariant. It is independent of the event observer.


(defun s14-observed-counts-p (families observed wanted)
 (if (endp families) t
    (and (equal (s14-fetched-bank-count (car families) observed) (if (member-eq (car families) wanted) 1 0))
         (s14-observed-counts-p (cdr families) observed wanted))))
(defun s14-at-most-one-fetched-row-p (families observed)
 (if (endp families) t
   (and (<= (s14-fetched-bank-count (car families) observed) 1)
        (s14-at-most-one-fetched-row-p (cdr families) observed))))
(defthm s14-counts-match-the-real-mask
 (equal (s14-observed-counts-p families (s14-captured-reads-at-mask lanes idx mask pre post) wanted)
        (s14-row-capacity-counts-p families lanes mask wanted))
 :hints (("Goal" :induct (len families) :in-theory (disable s14-captured-reads-at-mask s14-enabled-read-count s14-fetched-bank-count))))
(defthm s14-observed-one-bank-count
 (implies (and (s14-observed-counts-p families observed wanted) (member-equal bank families))
       (equal (s14-fetched-bank-count bank observed) (if (member-equal bank wanted) 1 0)))
 :hints (("Goal" :induct (len families) :in-theory (disable s14-fetched-bank-count))))
(defthm s14-qualified-counts-imply-native-bank-separation
 (implies (s14-observed-counts-p families observed wanted) (s14-at-most-one-fetched-row-p families observed))
 :hints (("Goal" :induct (len families) :in-theory (disable s14-fetched-bank-count))))
(defthm s14-native-count-at-most-one
 (implies (and (s14-at-most-one-fetched-row-p families observed) (member-equal bank families))
          (<= (s14-fetched-bank-count bank observed) 1))
 :hints (("Goal" :induct (len families) :in-theory (disable s14-fetched-bank-count))) :rule-classes :linear)
(defthm s14-native-count-zero-iff-absent
 (iff (member-equal bank (strip-cars rows)) (< 0 (s14-fetched-bank-count bank rows)))
 :hints (("Goal" :induct (len rows))))
(defthm s14-native-count-decreases-on-tail
 (<= (s14-fetched-bank-count bank (cdr observed)) (s14-fetched-bank-count bank observed))
 :rule-classes :linear)
(defthm s14-separation-is-preserved-in-the-tail
 (implies (s14-at-most-one-fetched-row-p families observed) (s14-at-most-one-fetched-row-p families (cdr observed)))
 :hints (("Goal" :induct (len families) :in-theory (disable s14-fetched-bank-count))))
(defthm s14-qualified-sampled-read-bank-keys-are-unique
 (implies (and (subsetp-equal (strip-cars rows) families) (s14-at-most-one-fetched-row-p families rows))
   (no-duplicatesp-equal (strip-cars rows)))
 :hints (("Goal" :induct (len rows)) ("Subgoal *1/1" :use ((:instance s14-native-count-at-most-one
       (bank (caar rows)) (observed rows))) :in-theory (disable s14-at-most-one-fetched-row-p s14-native-count-at-most-one))))
(defthm s14-filtered-bank-set-is-native
 (subsetp-equal (strip-cars (s14-captured-reads-at-mask lanes idx mask pre post)) (strip-cars lanes))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
                 :in-theory (disable s14-lane-address s14-lane-word logtail logbitp))))
(defthm s14-real-samples-form-a-record-list
 (alistp (s14-captured-reads-at-mask lanes idx mask pre post))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
                 :in-theory (disable s14-lane-address s14-lane-word logtail logbitp))))
(defun s14-native-address-family (addr)
 (cond ((eq (car addr) :unobserved-address) (cadr addr))
       ((eq (car addr) :physical-weight-address) :weights)
       ((eq (car addr) :rom) (case (cadr addr) ((:cos :sin) :rotary) (:exp :exp) (otherwise :weights)))
       (t (car addr))))
(defun s14-learned-roles-only (geom)
 (if (endp geom) t
   (and (not (member-eq (caar geom) '(:cos :sin :exp))) (s14-learned-roles-only (cdr geom)))))
(defthm s14-decoded-trained-word-has-its-native-family
 (implies (s14-learned-roles-only geom) (equal (s14-native-address-family (s14-probe-trained-address flat geom)) :weights))
 :hints (("Goal" :induct (s14-probe-trained-address flat geom)
                 :in-theory (disable floor mod acl2::tp-product))))
(defthm s14-decoded-physical-address-identifies-its-native-memory-bank
 (implies (member-equal bank *s14-read-bank-families*)
   (equal (s14-native-address-family (s14-probe-address bank logical-number)) bank))
 :hints (("Goal" :in-theory (e/d (s14-probe-address s14-native-address-family)
                                (s14-probe-trained-address floor mod)))))
(defun s14-physical-row-addresses-name-their-banks (rows)
 (if (endp rows) t
   (and (equal (s14-native-address-family (nth 2 (car rows))) (caar rows))
        (s14-physical-row-addresses-name-their-banks (cdr rows)))))
(defthm s14-sampled-addresses-name-the-real-memory-banks
 (implies (subsetp-equal (strip-cars lanes) *s14-read-bank-families*)
  (s14-physical-row-addresses-name-their-banks (s14-captured-reads-at-mask lanes idx mask pre post)))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
           :in-theory (e/d (s14-lane-address)
                            (s14-probe-address s14-native-address-family s14-probe-word s14-lane-word logtail logbitp)))))
(defthm s14-seen-native-event-has-its-bank
 (implies (and (s14-physical-row-addresses-name-their-banks rows)
               (member-equal event (s14-lane-events :read owner rows)))
          (member-equal (s14-native-address-family (nth 2 event)) (strip-cars rows)))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-address-family s14-native-count-zero-iff-absent))))
(defthm s14-unique-bank-fetches-always-have-unique-m1-read-events
 (implies (and (no-duplicatesp-equal (strip-cars rows)) (s14-physical-row-addresses-name-their-banks rows))
      (no-duplicatesp-equal (s14-lane-events :read owner rows)))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-address-family s14-native-count-zero-iff-absent))
  ("Subgoal *1/1" :use ((:instance s14-seen-native-event-has-its-bank
      (rows (cdr rows)) (event (list :read owner (nth 2 (car rows)) (nth 3 (car rows)))))))))


(defthm s14-member-native-row-has-member-bank
 (implies (member-equal row rows) (member-equal (car row) (strip-cars rows)))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-count-zero-iff-absent))))
(defthmd s14-qualified-observed-bank-is-wanted
 (implies (and (s14-observed-counts-p families rows wanted) (member-equal bank families)
               (member-equal bank (strip-cars rows)))
      (member-equal bank wanted))
 :hints (("Goal" :use ((:instance s14-observed-one-bank-count (observed rows)) s14-native-count-zero-iff-absent)
       :in-theory (disable s14-observed-one-bank-count s14-native-count-zero-iff-absent s14-observed-counts-p s14-fetched-bank-count member-equal strip-cars))))
(defthmd s14-qualified-observed-subset-only-needs-decoded-roles
 (implies (and (subsetp-equal xs rows) (subsetp-equal (strip-cars xs) families)
           (s14-observed-counts-p families rows wanted))
      (subsetp-equal (strip-cars xs) wanted))
 :hints (("Goal" :induct (len xs) :in-theory (disable s14-observed-counts-p s14-native-count-zero-iff-absent))
          ("Subgoal *1/1" :use ((:instance s14-qualified-observed-bank-is-wanted (bank (caar xs)))
                                (:instance s14-member-native-row-has-member-bank (row (car xs)))))))
(defthm s14-remove1-bank-key
 (implies (and (alistp rows) (member-equal row rows) (no-duplicatesp-equal (strip-cars rows)))
      (equal (assoc-equal k (remove1-equal row rows))
             (if (equal k (car row)) nil (assoc-equal k rows))))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-count-zero-iff-absent))))
(defthm s14-remove1-cannot-introduce-a-bank-key
 (implies (not (member-equal bank (strip-cars rows)))
          (not (member-equal bank (strip-cars (remove1-equal row rows)))))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-count-zero-iff-absent))))
(defthm s14-remove1-bank-keys-preserve-separation
 (implies (no-duplicatesp-equal (strip-cars rows)) (no-duplicatesp-equal (strip-cars (remove1-equal row rows))))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-count-zero-iff-absent))))
(defthm s14-remove1-bank-keys-form-an-alist
 (implies (alistp rows) (alistp (remove1-equal row rows))))
(defthm s14-unclaimed-reads-form-a-row-list
 (implies (alistp rows) (alistp (s14-unclaimed-read-rows roles rows)))
 :hints (("Goal" :induct (s14-unclaimed-read-rows roles rows) :in-theory (disable assoc-equal remove1-equal))))
(defthm s14-lookup-native-row-has-its-requested-key
 (implies (assoc-equal key rows) (equal (car (assoc-equal key rows)) key)))
(defthm s14-row-member-of-covered-bank-set
 (implies (and (subsetp-equal xs ys) (member-equal key xs)) (member-equal key ys)))
(defthm s14-unclaimed-bank-is-exactly-a-surplus-native-fetch
 (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows)))
  (equal (assoc-equal bank (s14-unclaimed-read-rows roles rows))
         (and (not (member-equal bank (s14-role-names roles))) (assoc-equal bank rows))))
 :hints (("Goal" :induct (s14-unclaimed-read-rows roles rows)
              :in-theory (disable s14-role-name assoc-equal remove1-equal s14-native-count-zero-iff-absent))))
(defthm s14-head-bank-is-in-alist
 (implies (and (alistp rows) (consp rows)) (assoc-equal (caar rows) rows)))
(defthm s14-alist-is-nil-or-consp
 (implies (and (alistp x) (not (consp x))) (not x)) :rule-classes nil)
(defthmd s14-all-qualified-native-fetches-are-consumed-by-the-operand-order
 (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
               (subsetp-equal (strip-cars rows) (s14-role-names roles)))
          (not (s14-unclaimed-read-rows roles rows)))
 :hints (("Goal" :use ((:instance s14-alist-is-nil-or-consp (x (s14-unclaimed-read-rows roles rows)))
                   (:instance s14-head-bank-is-in-alist (rows (s14-unclaimed-read-rows roles rows)))
                   (:instance s14-unclaimed-bank-is-exactly-a-surplus-native-fetch
                          (bank (caar (s14-unclaimed-read-rows roles rows))))
                   (:instance s14-key-absent-from-row-list (key (caar (s14-unclaimed-read-rows roles rows))))
                   (:instance s14-row-member-of-covered-bank-set
                       (key (caar (s14-unclaimed-read-rows roles rows)))
                       (xs (strip-cars rows)) (ys (s14-role-names roles))))
           :in-theory (disable assoc-equal s14-unclaimed-read-rows s14-unclaimed-bank-is-exactly-a-surplus-native-fetch
                s14-head-bank-is-in-alist s14-role-names strip-cars subsetp-equal no-duplicatesp-equal member-equal
                s14-native-count-zero-iff-absent))))


(defun s14-reference-arg-family (arg)
 (if (eq (car arg) :immediate) :immediate (s14-native-address-family (car arg))))
(defun s14-transaction-arg-families (args)
 (if (endp args) nil
    (cons (s14-reference-arg-family (car args)) (s14-transaction-arg-families (cdr args)))))
(defun s14-active-argument-reads (args wanted owner)
 (if (endp args) nil
    (let* ((item (car args)) (bank (s14-reference-arg-family item)))
      (if (and (not (eq bank :immediate)) (member-eq bank wanted))
          (cons (list :read owner (car item) (cadr item)) (s14-active-argument-reads (cdr args) wanted owner))
        (s14-active-argument-reads (cdr args) wanted owner)))))
(defun s14-requested-physical-offsets-match (args wanted rows lanes pre)
 (if (endp args) t
    (let* ((arg (car args)) (addr (car arg)) (bank (s14-reference-arg-family arg)) (row (assoc-eq bank rows))
           (lane (and row (nth (cadr row) lanes))))
       (and (or (eq bank :immediate) (not (member-eq bank wanted))
                (and row lane (natp (s14-flat-address addr)) (eq (car lane) bank)
                     (equal (s14-probe-word (nth 4 lane) pre) (- (s14-flat-address addr) (nfix (nth 1 lane))))
                     (natp (s14-probe-word (nth 4 lane) pre))
                     (s14-runtime-address-matches bank (s14-flat-address addr) addr)))
            (s14-requested-physical-offsets-match (cdr args) wanted rows lanes pre)))))
(defun s14-physical-data-registers-sample-storage (rows physical-read-image)
 (if (endp rows) t
    (let* ((row (car rows)) (source (assoc-equal (nth 2 row) physical-read-image)))
       (and source (integerp (cdr source)) (equal (nth 3 row) (cdr source))
            (s14-physical-data-registers-sample-storage (cdr rows) physical-read-image)))))
(defun s14-original-storage-matches-transaction-values (args wanted physical-read-image)
 (if (endp args) t
   (let* ((arg (car args)) (bank (s14-reference-arg-family arg))
          (source (assoc-equal (car arg) physical-read-image)))
     (and (or (eq bank :immediate) (not (member-eq bank wanted)) (and source (equal (cdr source) (cadr arg))))
          (s14-original-storage-matches-transaction-values (cdr args) wanted physical-read-image)))))
(defun s14-native-row-address-identity-p (rows lanes pre)
 (if (endp rows) t
    (let* ((row (car rows)) (lane (nth (cadr row) lanes)))
      (and lane (equal (car lane) (car row)) (equal (nth 2 row) (s14-lane-address lane nil pre))
           (s14-native-row-address-identity-p (cdr rows) lanes pre)))))
(defthmd s14-sampled-stored-row-value
 (implies (and (s14-physical-data-registers-sample-storage rows physical-read-image) (assoc-equal bank rows))
  (let* ((row (assoc-equal bank rows)) (source (assoc-equal (nth 2 row) physical-read-image)))
    (and source (integerp (cdr source)) (equal (nth 3 row) (cdr source)))))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-native-count-zero-iff-absent))))
(defthmd s14-sampled-row-has-the-physical-offset-at-its-own-lane
 (implies (and (s14-native-row-address-identity-p rows lanes pre) (assoc-equal bank rows))
    (let* ((row (assoc-equal bank rows)) (lane (nth (cadr row) lanes)))
      (and lane (equal (car lane) (car row)) (equal (nth 2 row) (s14-lane-address lane nil pre)))))
 :hints (("Goal" :induct (len rows) :in-theory (disable s14-lane-address))))
(defthmd s14-flat-base-plus-local-offset
 (implies (and (natp base) (natp flat)) (equal (+ base (- flat base)) flat))
 :hints (("Goal" :use ((:instance acl2::associativity-of-+ (acl2::x base) (acl2::y (- base)) (acl2::z flat)))
                  :in-theory (enable natp))))
(defthmd s14-address-decoding-exactly-recovers-the-physical-offset
 (implies (and (natp flat) (natp wire-address) (natp base) (equal wire-address (- flat base))
               (s14-runtime-address-matches bank flat addr))
       (equal (s14-probe-address bank (+ wire-address base)) addr))
 :hints (("Goal" :use (s14-flat-base-plus-local-offset (:instance s14-runtime-address-match-is-exact (number flat) (address addr)))
    :in-theory (disable s14-probe-address s14-runtime-address-matches))))
(defthmd s14-correctly-addressed-active-argument-has-its-postclock-read-value
 (implies (and (not (eq (s14-reference-arg-family arg) :immediate))
               (member-eq (s14-reference-arg-family arg) wanted)
               (s14-requested-physical-offsets-match (list arg) wanted rows lanes pre)
               (s14-native-row-address-identity-p rows lanes pre)
               (s14-physical-data-registers-sample-storage rows physical-read-image)
               (s14-original-storage-matches-transaction-values (list arg) wanted physical-read-image))
      (let ((row (assoc-eq (s14-reference-arg-family arg) rows)))
        (and row (equal (nth 2 row) (car arg)) (equal (nth 3 row) (cadr arg)))))
 :hints (("Goal" :use ((:instance s14-sampled-stored-row-value (bank (s14-reference-arg-family arg)))
                       (:instance s14-sampled-row-has-the-physical-offset-at-its-own-lane (bank (s14-reference-arg-family arg)))
                       (:instance s14-address-decoding-exactly-recovers-the-physical-offset
                          (bank (s14-reference-arg-family arg)) (addr (car arg)) (flat (s14-flat-address (car arg)))
                          (wire-address (s14-probe-word (nth 4 (nth (cadr (assoc-eq (s14-reference-arg-family arg) rows)) lanes)) pre))
                          (base (nfix (nth 1 (nth (cadr (assoc-eq (s14-reference-arg-family arg) rows)) lanes))))))
         :in-theory (e/d (s14-requested-physical-offsets-match s14-original-storage-matches-transaction-values s14-lane-address)
                         (s14-probe-word s14-probe-address s14-runtime-address-matches s14-reference-arg-family s14-flat-address
                          s14-physical-data-registers-sample-storage s14-native-row-address-identity-p assoc-equal nth)))))


(defun s14-valid-indexed-physical-word-lanes (lanes idx universe)
 (if (endp lanes) t
    (and (consp (car lanes)) (equal (nth idx universe) (car lanes))
         (s14-valid-indexed-physical-word-lanes (cdr lanes) (1+ (nfix idx)) universe))))
(assert-event (s14-valid-indexed-physical-word-lanes acl2::*s14-native-event-lanes* 0 acl2::*s14-native-event-lanes*))
(defthmd s14-sampled-read-rows-have-physical-indexed-addresses
 (implies (s14-valid-indexed-physical-word-lanes lanes idx universe)
     (s14-native-row-address-identity-p (s14-captured-reads-at-mask lanes idx mask pre post) universe pre))
 :hints (("Goal" :induct (s14-captured-reads-at-mask lanes idx mask pre post)
     :in-theory (disable s14-lane-address s14-lane-word logbitp logtail nth))))
(defun s14-tandem-role-arg-induct (roles args)
 (if (endp roles) args (s14-tandem-role-arg-induct (cdr roles) (cdr args))))
(defthmd s14-absent-role-has-no-observed-bank
 (implies (and (subsetp-equal (strip-cars rows) wanted) (not (member-equal bank wanted)))
          (not (assoc-equal bank rows)))
 :hints (("Goal" :use ((:instance s14-row-member-of-covered-bank-set (key bank) (xs (strip-cars rows)) (ys wanted))
                       (:instance s14-key-absent-from-row-list (key bank)))
  :in-theory (disable strip-cars subsetp-equal member-equal assoc-equal s14-native-count-zero-iff-absent))))
(defthmd s14-projected-enabled-read-values-are-the-original-operand-values
 (implies (and (equal (s14-role-names roles) (s14-transaction-arg-families args))
               (subsetp-equal (strip-cars rows) wanted) (not (member-eq :immediate wanted))
               (s14-requested-physical-offsets-match args wanted rows lanes pre)
               (s14-native-row-address-identity-p rows lanes pre)
               (s14-physical-data-registers-sample-storage rows physical-read-image)
               (s14-original-storage-matches-transaction-values args wanted physical-read-image))
   (equal (s14-read-operand-events roles rows owner) (s14-active-argument-reads args wanted owner)))
 :hints (("Goal" :induct (s14-tandem-role-arg-induct roles args)
    :in-theory (disable s14-probe-word s14-lane-address s14-native-address-family s14-reference-arg-family
          s14-native-row-address-identity-p s14-physical-data-registers-sample-storage
          s14-runtime-address-matches s14-probe-address s14-flat-address assoc-equal nth strip-cars subsetp-equal
          s14-role-name member-equal s14-native-row-read-event s14-native-count-zero-iff-absent))
  ("Subgoal *1/2" :use ((:instance s14-correctly-addressed-active-argument-has-its-postclock-read-value (arg (car args)))
                         (:instance s14-absent-role-has-no-observed-bank (bank (s14-role-name (car roles)))))
       :in-theory (e/d (s14-native-row-read-event)
                       (s14-probe-word s14-lane-address s14-native-address-family s14-reference-arg-family
                        s14-native-row-address-identity-p s14-physical-data-registers-sample-storage
                        s14-runtime-address-matches s14-probe-address s14-flat-address assoc-equal nth strip-cars
                        subsetp-equal s14-role-name member-equal s14-native-count-zero-iff-absent)))))


(defthm s14-bank-list-subset-self (subsetp-equal x x))
(defthm s14-subset-of-families-transitive
 (implies (and (subsetp-equal x y) (subsetp-equal y z)) (subsetp-equal x z))
 :rule-classes nil)
(defthmd s14-qualified-physical-read-rows-satisfy-v2-for-m1-values
 (implies (and (alistp rows) (s14-observed-counts-p families rows wanted)
               (subsetp-equal (strip-cars rows) families)
               (subsetp-equal wanted (s14-role-names roles)) (not (member-equal :immediate wanted))
               (s14-physical-row-addresses-name-their-banks rows)
               (equal (s14-role-names roles) (s14-transaction-arg-families args))
               (s14-requested-physical-offsets-match args wanted rows lanes pre)
               (s14-native-row-address-identity-p rows lanes pre)
               (s14-physical-data-registers-sample-storage rows physical-read-image)
               (s14-original-storage-matches-transaction-values args wanted physical-read-image))
    (acl2::tp-v2-effects-okp (s14-active-argument-reads args wanted owner)
                             (s14-lane-events :read owner (s14-order-physical-reads roles rows))))
 :hints (("Goal" :use ((:instance s14-qualified-observed-subset-only-needs-decoded-roles (xs rows))
          (:instance s14-qualified-counts-imply-native-bank-separation (observed rows))
          s14-qualified-sampled-read-bank-keys-are-unique
          s14-all-qualified-native-fetches-are-consumed-by-the-operand-order
          s14-unique-bank-fetches-always-have-unique-m1-read-events
          s14-projected-enabled-read-values-are-the-original-operand-values
          s14-ordered-enabled-native-lanes-satisfy-the-v2-operand-read-order
          (:instance s14-subset-of-families-transitive (x (strip-cars rows)) (y wanted) (z (s14-role-names roles))))
          :in-theory (union-theories '(s14-bank-list-subset-self acl2::true-listp-when-alistp) (theory 'minimal-theory)) :do-not-induct t)))
(defun s14-complete-routed-fetch-rows (mask pre post)
  (s14-captured-reads-at-mask acl2::*s14-native-event-lanes* 0 mask pre post))
(defthmd s14-mechanical-native-read-table-has-all-family-and-address-properties
 (let ((rows (s14-complete-routed-fetch-rows mask pre post)))
  (and (alistp rows) (subsetp-equal (strip-cars rows) *s14-read-bank-families*)
       (s14-physical-row-addresses-name-their-banks rows)
       (s14-native-row-address-identity-p rows acl2::*s14-native-event-lanes* pre)))
 :hints (("Goal" :use ((:instance s14-real-samples-form-a-record-list (lanes acl2::*s14-native-event-lanes*) (idx 0))
   (:instance s14-filtered-bank-set-is-native (lanes acl2::*s14-native-event-lanes*) (idx 0))
   (:instance s14-sampled-addresses-name-the-real-memory-banks (lanes acl2::*s14-native-event-lanes*) (idx 0))
   (:instance s14-sampled-read-rows-have-physical-indexed-addresses (lanes acl2::*s14-native-event-lanes*) (idx 0)
       (universe acl2::*s14-native-event-lanes*))
   (:instance s14-subset-of-families-transitive
      (x (strip-cars (s14-complete-routed-fetch-rows mask pre post))) (y (strip-cars acl2::*s14-native-event-lanes*))
      (z *s14-read-bank-families*)))
   :in-theory (union-theories '(s14-complete-routed-fetch-rows (:e strip-cars) (:e subsetp-equal)
                  (:e s14-valid-indexed-physical-word-lanes)) (theory 'minimal-theory)) :do-not-induct t)))
(defthmd s14-certified-native-ordered-fetch-values-satisfy-m1-v2
 (let ((rows (s14-complete-routed-fetch-rows mask pre post)))
 (implies (and (s14-row-capacity-counts-p *s14-read-bank-families* acl2::*s14-native-event-lanes* mask wanted)
               (subsetp-equal wanted (s14-role-names roles)) (not (member-eq :immediate wanted))
               (equal (s14-role-names roles) (s14-transaction-arg-families args))
               (s14-requested-physical-offsets-match args wanted rows acl2::*s14-native-event-lanes* pre)
               (s14-physical-data-registers-sample-storage rows physical-read-image)
               (s14-original-storage-matches-transaction-values args wanted physical-read-image))
      (acl2::tp-v2-effects-okp (s14-active-argument-reads args wanted owner)
                               (s14-lane-events :read owner (s14-order-physical-reads roles rows)))))
 :hints (("Goal" :use (s14-mechanical-native-read-table-has-all-family-and-address-properties
    (:instance s14-counts-match-the-real-mask (idx 0) (lanes acl2::*s14-native-event-lanes*) (families *s14-read-bank-families*))
    (:instance s14-qualified-physical-read-rows-satisfy-v2-for-m1-values
        (rows (s14-complete-routed-fetch-rows mask pre post)) (lanes acl2::*s14-native-event-lanes*) (families *s14-read-bank-families*)))
     :in-theory (union-theories '(s14-complete-routed-fetch-rows) (theory 'minimal-theory)) :do-not-induct t)))
