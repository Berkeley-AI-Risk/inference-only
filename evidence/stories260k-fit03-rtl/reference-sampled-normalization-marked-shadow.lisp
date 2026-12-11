(in-package "ACL2")
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/sets" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthm s03-membership-after-removing-a-cache-key
  (iff (member-equal key (remove-equal written dirty))
       (and (not (equal key written)) (member-equal key dirty)))))

(defun-sk s03-marked-normalization-lanes-are-clean-p (marks dirty)
  (forall lane
    (implies (and (unsigned-byte-p 6 lane) (s14-word-defined (list :n lane) marks))
      (not (member-equal (m5d-key (list :n lane)) dirty)))))

(in-theory (disable s03-marked-normalization-lanes-are-clean-p
                    s03-marked-normalization-lanes-are-clean-p-necc))

(defthmd s03-an-empty-scratch-mask-marks-no-normalization-lane
  (s03-marked-normalization-lanes-are-clean-p nil dirty)
  :hints (("Goal"
           :in-theory (union-theories '(s03-marked-normalization-lanes-are-clean-p
                                        s14-word-defined tp-get assoc-equal cdr-cons (:e endp) (:e cdr) (:e nfix) bitops::logbitp-n-0)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-normalization-store-mark-identifies-the-same-cache-address
  (implies (and (unsigned-byte-p 6 lane)
                (equal (s14-cold-group destination) (s14-cold-group (list :n lane)))
                (equal (s14-cold-bit destination) (s14-cold-bit (list :n lane))))
    (equal (m5d-key destination) (m5d-key (list :n lane))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-cold-group s14-cold-bit m5d-key nfix
                                        unsigned-byte-p integer-range-p natp car-cons cdr-cons cons-equal
                                        (:e last) (:e butlast) (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-removing-a-cache-key-without-a-new-scratch-mark-keeps-the-clean-lanes
  (implies (s03-marked-normalization-lanes-are-clean-p marks dirty)
    (s03-marked-normalization-lanes-are-clean-p marks (remove-equal key dirty)))
  :hints (("Goal"
           :use ((:instance s03-marked-normalization-lanes-are-clean-p-necc
                            (lane (s03-marked-normalization-lanes-are-clean-p-witness marks (remove-equal key dirty)))))
           :expand ((s03-marked-normalization-lanes-are-clean-p marks (remove-equal key dirty)))
           :in-theory (union-theories '(s03-membership-after-removing-a-cache-key)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-marking-a-store-and-clearing-its-cache-key-keeps-the-clean-lanes
  (implies (s03-marked-normalization-lanes-are-clean-p marks dirty)
    (s03-marked-normalization-lanes-are-clean-p
      (s14-mark-word destination marks) (remove-equal (m5d-key destination) dirty)))
  :hints (("Goal"
           :use ((:instance s03-marked-normalization-lanes-are-clean-p-necc
                            (lane (s03-marked-normalization-lanes-are-clean-p-witness
                                    (s14-mark-word destination marks)
                                    (remove-equal (m5d-key destination) dirty))))
                 (:instance s03-the-normalization-store-mark-identifies-the-same-cache-address
                            (lane (s03-marked-normalization-lanes-are-clean-p-witness
                                    (s14-mark-word destination marks)
                                    (remove-equal (m5d-key destination) dirty)))))
           :expand ((s03-marked-normalization-lanes-are-clean-p
                      (s14-mark-word destination marks) (remove-equal (m5d-key destination) dirty)))
           :in-theory (union-theories '(s14-exact-definition-after-a-cold-shadow-store
                                        s03-membership-after-removing-a-cache-key)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-normalization-mark-and-the-cache-key-track-the-same-retiring-store
  (implies (s03-marked-normalization-lanes-are-clean-p marks dirty)
    (s03-marked-normalization-lanes-are-clean-p
      (s14-marks-after-instruction decoded marks) (remove-equal (m5d-dest-key decoded) dirty)))
  :hints (("Goal"
           :use ((:instance s03-marking-a-store-and-clearing-its-cache-key-keeps-the-clean-lanes
                            (destination (tp-address (cadar decoded) (cadr decoded))))
                 (:instance s03-removing-a-cache-key-without-a-new-scratch-mark-keeps-the-clean-lanes
                            (key (m5d-dest-key decoded))))
           :in-theory (union-theories '(s14-marks-after-instruction m5d-dest-key)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-reference-transaction-opcode-does-not-depend-on-ram
  (equal (car (tp-transaction decoded ram rom tape)) (caar decoded))
  :hints (("Goal"
           :in-theory (union-theories '(tp-transaction car-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-valid-active-greedy-opcode-is-the-decoded-opcode
  (implies (and (m5d-engine-valid rom greedy) (not (zp (tp-get :age greedy))))
    (equal (car (tp-get :txn greedy))
           (caar (tp-decode (car (tp-get :plan greedy)) (tp-get :index greedy)))))
  :hints (("Goal"
           :in-theory (union-theories '(m5d-engine-valid m5d-inflight nfix natp zp
                                        s03-the-reference-transaction-opcode-does-not-depend-on-ram)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-current-schedule-has-the-same-head-after-appending
  (implies (consp plan)
    (equal (car (append plan tail)) (car plan)))
  :hints (("Goal" :expand ((append plan tail))))))

(defthmd s03-the-aligned-sampled-clock-and-canonical-shadow-retire-the-same-instruction
  (let* ((index (tp-get :index greedy))
         (decoded (tp-decode (car (tp-get :plan greedy)) index)))
    (implies (and (s03-reference-core-matches-p sampled greedy tail)
                  (consp (tp-get :plan sampled))
                  (m5d-engine-valid rom greedy))
      (and (equal (tp-decode (car (tp-get :plan sampled)) (nfix (tp-get :index sampled))) decoded)
           (iff (s03-reference-clock-retires-instruction-p rom sampled)
                (equal (1+ (nfix (tp-get :age greedy)))
                       (tp-slot (car (tp-transaction decoded shadow rom (tp-get :tape greedy)))))))))
  :hints (("Goal"
           :use (s03-the-valid-active-greedy-opcode-is-the-decoded-opcode
                 (:instance s03-a-nonempty-current-schedule-has-the-same-head-after-appending
                            (plan (tp-get :plan sampled))))
           :in-theory (union-theories '(s03-reference-core-matches-p s03-reference-core-data m5d-engine-valid
                                        s03-reference-clock-retires-instruction-p
                                        s03-the-reference-transaction-opcode-does-not-depend-on-ram
                                        binary-append car-cons cdr-cons cons-equal nfix natp zp
                                        acl2::commutativity-of-+ acl2::fold-consts-in-+
                                        (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd stories260k-fit03-marked-normalization-lanes-are-clean-after-every-aligned-reference-clock
  (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                (consp (tp-get :plan sampled))
                (s03-marked-normalization-lanes-are-clean-p marks dirty))
    (s03-marked-normalization-lanes-are-clean-p
      (s03-reference-clock-scratch-marks rom sampled marks)
      (cadr (m5d-cache-shadow-step rom greedy shadow dirty))))
  :hints (("Goal"
           :use (s03-the-aligned-sampled-clock-and-canonical-shadow-retire-the-same-instruction
                 (:instance s03-a-normalization-mark-and-the-cache-key-track-the-same-retiring-store
                            (decoded (tp-decode (car (tp-get :plan greedy)) (tp-get :index greedy)))))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-clock-scratch-marks
                                        m5d-cache-shadow-step car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd stories260k-fit03-each-marked-normalization-lane-reads-the-same-word-in-the-cached-and-canonical-ram
  (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                (s03-marked-normalization-lanes-are-clean-p marks dirty)
                (unsigned-byte-p 6 lane)
                (s14-word-defined (list :n lane) marks))
    (equal (tp-read (list :n lane) (tp-get :ram sampled) rom (tp-get :tape sampled))
           (tp-read (list :n lane) shadow rom (tp-get :tape sampled))))
  :hints (("Goal"
           :use (s03-marked-normalization-lanes-are-clean-p-necc
                 (:instance m5d-equal-read
                            (addr (list :n lane)) (a (tp-get :ram sampled)) (b shadow)
                            (tape (tp-get :tape sampled))))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p
                                        s03-reference-core-data m5d-cache-shadow-p
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
