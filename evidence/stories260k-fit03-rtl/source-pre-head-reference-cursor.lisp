(in-package "SV")
(include-book "source-pre-head-cursor-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-core-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-fitted-site"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "cursor-refinement/cursor-refinement" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-sampled-source-cursor-aligned-p (prior rom sampled greedy tail shadow dirty)
  (b* ((cursor (s03-pre-head-saved-cursor prior)))
    (and (s14-progress-domain cursor)
         (acl2::s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
         (equal (acl2::m5d-logical-cursor cursor) (acl2::m5d-reference-cursor greedy))
         (equal (len (acl2::tp-get :tape sampled)) (1+ (nth 9 cursor))))))

(local (defthmd s03-starting-either-reference-engine-keeps-the-logical-input-tape
  (equal (acl2::tp-get :tape (acl2::m5d-start-engine plan owner idle)) (acl2::tp-get :tape idle))
  :hints (("Goal" :in-theory (enable acl2::tp-set acl2::tp-get acl2::m5d-start-engine)))))

(local (defthmd s03-the-reference-engine-start-projection-is-its-plan-at-zero-index-and-age
  (equal (acl2::m5d-reference-cursor (acl2::m5d-start-engine plan owner idle))
         (list plan 0 0))
  :hints (("Goal" :in-theory (enable acl2::m5d-reference-cursor acl2::m5d-start-engine acl2::tp-set acl2::tp-get)))))

(local (defthmd s03-the-initial-working-cursor-selects-the-literal-requested-reference-plan
  (let* ((end (1- length)) (cursor (list 1 0 0 0 0 0 0 0 start end)))
    (implies (and (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end))
      (and (s14-progress-domain cursor)
           (equal (acl2::m5d-logical-cursor cursor)
                  (list (acl2::tp-plan start (- length start)) 0 0))
           (equal (1+ (nth 9 cursor)) length))))
  :hints (("Goal"
           :use ((:instance s14-accepted-range-enters-progress-domain (first start) (limit (1- length)))
                 (:instance acl2::m5d-entry-is-precisely-the-requested-tp-plan (acl2::pos start) (acl2::limit (1- length))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp nth car-cons cdr-cons
                                        (:e zp) (:e nfix) (:e binary-+) (:e expt) (:e unary--)
                                        associativity-of-+ commutativity-of-+ acl2::fold-consts-in-+
                                        acl2::unicity-of-0 acl2::fix)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-an-accepted-source-launch-aligns-the-physical-working-cursor-with-the-sampled-reference
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (tape (acl2::tp-get :tape idle))
       (start (nfix (acl2::tp-get :cached idle)))
       (end (1- (len tape)))
       (sampled (acl2::m5d-start-engine (acl2::ts-core-plan start tape) owner idle))
       (greedy (acl2::m5d-start-engine (acl2::tp-plan start (- (len tape) start)) owner idle))
       (tail (acl2::s03-reference-greedy-tail start tape))
       (shadow (acl2::m5d-prefix-ram rom (take start tape))))
    (implies (and (acl2::m5d-idle-numerical-p idle rom)
                  (unsigned-byte-p 7 start) (unsigned-byte-p 7 end) (<= start end)
                  (equal (s03-core-saved-fault prior) 0)
                  (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-head-contact "first_pos" pre) start)
                  (equal (s03-head-contact "last_pos" pre) end))
      (s03-sampled-source-cursor-aligned-p next rom sampled greedy tail shadow acl2::*m5d-head-writes*)))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-a-sampled-launch-from-valid-cached-memory-opens-a-fresh-canonical-core-shadow
                            (acl2::rom rom) (acl2::idle idle) (acl2::owner owner))
                 (:instance stories260k-fit03-an-accepted-launch-saves-the-full-working-cursor-at-the-requested-tape-prefix
                            (first (nfix (acl2::tp-get :cached idle))) (lastp (1- (len (acl2::tp-get :tape idle)))))
                 (:instance s03-the-initial-working-cursor-selects-the-literal-requested-reference-plan
                            (length (len (acl2::tp-get :tape idle))) (start (nfix (acl2::tp-get :cached idle)))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p s03-head-contact
                                        s03-starting-either-reference-engine-keeps-the-logical-input-tape
                                        s03-the-reference-engine-start-projection-is-its-plan-at-zero-index-and-age
                                        (:e svar) nth car-cons cdr-cons (:e zp) (:e nfix) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-a-running-physical-cursor-is-the-canonical-numbered-tuple
  (implies (and (s14-progress-domain cursor) (true-listp cursor) (equal (len cursor) 10))
    (equal (list 1 0 (nth 2 cursor) (nth 3 cursor) (nth 4 cursor) (nth 5 cursor)
                 (nth 6 cursor) (nth 7 cursor) (nth 8 cursor) (nth 9 cursor))
           cursor))
  :hints (("Goal"
           :use (s03-a-progress-cursor-has-the-canonical-word-widths
                 s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor)
           :in-theory (union-theories '(s03-cursor-in-reference-field-order s03-cursor-in-launch-field-order
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-canonical-cursor-steps-one-reference-clock-on-a-quiet-pre-head-row
  (b* (((list controls next) (s14-progress-row cursor 91)))
    (implies (and (s14-progress-domain cursor) (true-listp cursor) (equal (len cursor) 10)
                  (equal (nth 4 controls) 0) (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))
      (and (s14-progress-domain next)
           (equal (acl2::m5d-logical-cursor next)
                  (acl2::m5d-next-program-cursor (acl2::m5d-logical-cursor cursor))))))
  :hints (("Goal"
           :use (s03-a-progress-cursor-has-the-canonical-word-widths
                 s03-a-running-physical-cursor-is-the-canonical-numbered-tuple
                 (:instance s14-no-stall-on-a-nonfaulting-running-clock
                            (pc (nth 2 cursor)) (age (nth 3 cursor)) (i (nth 4 cursor))
                            (j (nth 5 cursor)) (k (nth 6 cursor)) (ell (nth 7 cursor))
                            (pos (nth 8 cursor)) (limit (nth 9 cursor)) (status 91))
                 (:instance m5d-actual-fitted-clock-refines-the-m1-cursor-and-deadline
                            (pc (nth 2 cursor)) (age (nth 3 cursor)) (i (nth 4 cursor))
                            (j (nth 5 cursor)) (k (nth 6 cursor)) (ell (nth 7 cursor))
                            (pos (nth 8 cursor)) (limit (nth 9 cursor)) (status 91)))
           :in-theory (union-theories '(s14-progress-preserved (:e unsigned-byte-p) (:e bitp)
                                        (:e equal) (:e eql) nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-sampled-core-clock-preserves-the-input-tape
  (equal (acl2::tp-get :tape (mv-nth 0 (acl2::ts-core-clock rom sampled))) (acl2::tp-get :tape sampled))
  :hints (("Goal"
           :in-theory (e/d (acl2::ts-core-clock acl2::ts-score acl2::ts-update acl2::ts-write-row
                            acl2::tp-get acl2::tp-set)
                           (acl2::tp-plan acl2::tp-decode acl2::tp-transaction acl2::tp-read acl2::tp-slot
                            acl2::tp-write acl2::tp-reads))))))

(local (defthmd s03-cursor-fault-and-pc-use-their-indexed-list-projections
  (and (equal (nth 1 cursor) (cadr cursor)) (equal (nth 2 cursor) (caddr cursor)))
  :hints (("Goal" :in-theory (enable nth)))))

(defthm stories260k-fit03-the-physical-pre-head-cursor-and-the-sampled-reference-advance-together
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       ((mv sampled-next & &) (acl2::ts-core-clock rom sampled))
       ((mv greedy-next & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled))
                  (< (nth 2 (s03-pre-head-saved-cursor prior)) 98)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (s03-sampled-source-cursor-aligned-p next rom sampled-next greedy-next tail (car cache) (cadr cache))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                 s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance acl2::stories260k-fit03-an-active-sampled-reference-clock-keeps-the-fresh-canonical-core-shadow
                            (acl2::rom rom) (acl2::sampled sampled) (acl2::greedy greedy) (acl2::tail tail)
                            (acl2::shadow shadow) (acl2::dirty dirty))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-the-canonical-cursor-steps-one-reference-clock-on-a-quiet-pre-head-row
                            (cursor (s03-pre-head-saved-cursor prior)))
                 s03-the-sampled-core-clock-preserves-the-input-tape
                 (:instance acl2::m5d-actual-engine-projected-one-clock (acl2::rom rom) (acl2::s greedy)))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p acl2::s03-sampled-core-fresh-shadow-p
                                        s03-cursor-fault-and-pc-use-their-indexed-list-projections)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defund s03-fitted-transaction-from-working-cursor (cursor rom tape)
  (b* (((list & & pc & i j k ell pos &) cursor)
       (index (acl2::m5d-pc-index pc ell pos i j k))
       (block (acl2::m5d-source-block pc ell pos)))
    (acl2::tp-transaction (acl2::tp-decode block index)
                         (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape) rom tape)))

(defthm stories260k-fit03-an-aligned-physical-cursor-selects-the-exact-fresh-sampled-reference-transaction
  (let ((cursor (s03-pre-head-saved-cursor prior)) (tape (acl2::tp-get :tape sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)))
      (equal (acl2::tp-transaction (acl2::tp-decode (car (acl2::tp-get :plan sampled)) (acl2::tp-get :index sampled))
                                  (acl2::tp-get :ram sampled) rom tape)
             (s03-fitted-transaction-from-working-cursor cursor rom tape))))
  :hints (("Goal"
           :use (s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-a-running-physical-cursor-is-the-canonical-numbered-tuple
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance m5d-running-hardware-has-the-source-coordinate
                            (pc (nth 2 (s03-pre-head-saved-cursor prior))) (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (i (nth 4 (s03-pre-head-saved-cursor prior))) (j (nth 5 (s03-pre-head-saved-cursor prior)))
                            (k (nth 6 (s03-pre-head-saved-cursor prior))) (ell (nth 7 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior))) (limit (nth 9 (s03-pre-head-saved-cursor prior))))
                 (:instance acl2::stories260k-fit03-a-cached-sampled-transaction-at-an-aligned-site-uses-the-fresh-fitted-computation-prefix
                            (acl2::rom rom) (acl2::sampled sampled) (acl2::greedy greedy) (acl2::tail tail)
                            (acl2::shadow shadow) (acl2::dirty dirty)
                            (acl2::pc (nth 2 (s03-pre-head-saved-cursor prior))) (acl2::age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (acl2::i (nth 4 (s03-pre-head-saved-cursor prior))) (acl2::j (nth 5 (s03-pre-head-saved-cursor prior)))
                            (acl2::k (nth 6 (s03-pre-head-saved-cursor prior))) (acl2::ell (nth 7 (s03-pre-head-saved-cursor prior)))
                            (acl2::pos (nth 8 (s03-pre-head-saved-cursor prior))) (acl2::limit (nth 9 (s03-pre-head-saved-cursor prior)))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p s03-fitted-transaction-from-working-cursor
                                        nth (:e zp) (:e nfix) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
