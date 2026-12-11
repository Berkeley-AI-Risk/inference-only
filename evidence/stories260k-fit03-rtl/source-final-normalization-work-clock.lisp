(in-package "SV")
(include-book "source-final-normalization-lane-count"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-control-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-the-final-normalization-prefix-count-fits-the-bank
  (implies (and (unsigned-byte-p 6 lane) (<= 90 pc) (< pc 98))
    (let ((count (s03-final-normalization-lane-count (list 1 0 pc age lane 0 0 0 pos pos))))
      (and (natp count) (<= count 64)
           (implies (equal pc 97) (equal count lane)))))
  :hints (("Goal" :in-theory (enable s03-final-normalization-lane-count unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-the-physical-final-normalization-region-starts-with-an-empty-completed-prefix
  (implies (equal (nth 2 (s03-pre-head-saved-cursor prior)) 90)
    (s03-normalization-prefix-matches-p
     (s03-final-normalization-lane-count (s03-pre-head-saved-cursor prior))
     prior (s03-completed-final-normalization tape) tape))
  :hints (("Goal"
           :in-theory (e/d (s03-final-normalization-lane-count s03-normalization-prefix-matches-p
                            unsigned-byte-p integer-range-p)
                           (s03-pre-head-saved-cursor s03-completed-final-normalization
                            s03-physical-final-normalization-word acl2::tp-read))))
  :rule-classes nil)

(local (defthmd s03-the-actual-final-normalization-cursor-follows-the-certified-lane-count
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (next-cursor (s03-pre-head-saved-cursor next)))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s14-progress-domain cursor) (<= 90 pc) (< pc 98)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (and (<= 90 (nth 2 next-cursor)) (<= (nth 2 next-cursor) 98)
           (equal (s03-final-normalization-lane-count next-cursor)
                  (+ (s03-final-normalization-lane-count cursor)
                     (if (and (equal pc 97) (equal age 7)) 1 0))))))
  :hints (("Goal"
           :use (stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                 stories260k-fit03-the-final-normalization-schedule-counts-a-lane-at-each-physical-saturation-retirement)
           :in-theory (union-theories '(nth car-cons cdr-cons default-car default-cdr
                                        (:e zp) (:e binary-+) (:e equal) (:e <))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-a-correct-final-normalization-clock-advances-the-actual-cursor-and-its-completed-bank
  (b* (((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pins common)))
       (cursor (list 1 0 pc age lane 0 0 0 pos pos))
       (next-cursor (s03-pre-head-saved-cursor next))
       (count (s03-final-normalization-lane-count cursor))
       (normalized (s03-completed-final-normalization tape))
       (write (and (equal pc 97) (equal age 7))))
    (implies (and (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s14-progress-domain cursor) (<= 90 pc) (< pc 98)
                  (unsigned-byte-p 6 lane) (consp tape)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (s03-normalization-prefix-matches-p count prior normalized tape)
                  (implies write
                    (equal (4vec-zero-ext 16 (s03-head-contact "result" pre))
                           (loghead 16 (nth 3 (acl2::s03-reference-final-normalization-retirement
                                               lane (acl2::stories260k-fixed-rom) tape))))))
      (and (<= 90 (nth 2 next-cursor)) (<= (nth 2 next-cursor) 98)
           (s03-normalization-prefix-matches-p
            (s03-final-normalization-lane-count next-cursor) next normalized tape))))
  :hints (("Goal"
           :cases ((and (equal pc 97) (equal age 7)))
           :use (s03-the-final-normalization-prefix-count-fits-the-bank
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age lane 0 0 0 pos pos)))
                 s03-the-actual-final-normalization-cursor-follows-the-certified-lane-count
                 stories260k-fit03-the-released-final-normalization-memory-ports-follow-the-saved-cursor
                 (:instance stories260k-fit03-a-final-normalization-clock-preserves-or-extends-the-completed-reference-lane-prefix
                            (column 0) (count (s03-final-normalization-lane-count (list 1 0 pc age lane 0 0 0 pos pos)))
                            (normalized (s03-completed-final-normalization tape)))
                 (:instance stories260k-fit03-a-correctly-retiring-final-saturation-extends-the-physical-bank-by-one-fresh-lane
                            (column 0)))
           :in-theory (union-theories '(nth len true-listp car-cons cdr-cons default-car default-cdr natp
                                        acl2::unicity-of-0 acl2::commutativity-of-+ acl2::fix
                                        (:e unsigned-byte-p) (:e member-equal) (:e binary-+)
                                        (:e <) (:e equal) (:e zp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(defthm stories260k-fit03-the-completed-prefix-on-arrival-at-pc98-provides-the-actual-fresh-head-input
  (let ((cursor (s03-pre-head-saved-cursor saved))
        (normalized (s03-completed-final-normalization tape)))
    (implies (and (equal (nth 2 cursor) 98)
                  (s03-normalization-prefix-matches-p
                   (s03-final-normalization-lane-count cursor) saved normalized tape))
      (s03-physical-normalization-matches-reference-p saved normalized tape)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-all-64-completed-final-normalization-lanes-establish-the-vocabulary-head-input-relation
                            (prior saved) (normalized (s03-completed-final-normalization tape))))
           :in-theory (union-theories '(s03-final-normalization-lane-count (:e <)) (theory 'minimal-theory))))
  :rule-classes nil)
