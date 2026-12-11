(in-package "SV")
(include-book "source-embedding-slot-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-embedding-slot-writeback"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun-sk s03-embedding-activation-prefix-matches-p (count saved token ram tape)
  (forall probe
    (implies (and (unsigned-byte-p 6 probe) (< probe count))
      (equal (s03-physical-pre-normalization-x-word probe saved)
             (loghead 16 (acl2::tp-read (list :rom :emb 0 token probe) ram (acl2::stories260k-fixed-rom) tape))))))

(local (defthmd s03-matching-the-embedding-prefix-witness-establishes-the-universal-bank-relation
  (let ((probe (s03-embedding-activation-prefix-matches-p-witness count saved token ram tape)))
    (implies (implies (and (unsigned-byte-p 6 probe) (< probe count))
               (equal (s03-physical-pre-normalization-x-word probe saved)
                      (loghead 16 (acl2::tp-read (list :rom :emb 0 token probe) ram
                                                (acl2::stories260k-fixed-rom) tape))))
      (s03-embedding-activation-prefix-matches-p count saved token ram tape)))
  :hints (("Goal" :expand ((s03-embedding-activation-prefix-matches-p count saved token ram tape))
           :in-theory (theory 'minimal-theory)))))

(defund s03-embedding-scan-cursor (lane pos limit)
  (if (< lane 64) (list 1 0 1 0 lane 0 0 0 pos limit)
    (list 1 0 2 0 0 0 0 0 pos limit)))

(local (defthmd s03-a-live-embedding-lane-advances-to-the-next-row-or-the-first-sum-instruction
  (implies (unsigned-byte-p 6 lane)
    (and (equal (s03-embedding-scan-cursor lane pos limit) (list 1 0 1 0 lane 0 0 0 pos limit))
         (equal (s03-embedding-cursor-successor 1 7 lane pos limit)
                (s03-embedding-scan-cursor (1+ lane) pos limit))))
  :hints (("Goal" :in-theory (enable s03-embedding-scan-cursor s03-embedding-cursor-successor unsigned-byte-p integer-range-p)))))

(local (defthmd s03-one-embedding-row-extends-the-matching-prefix-and-preserves-the-tape-token
  (b* ((common (s260-source-configuration))
       (entry (s03-embedding-scan-cursor lane pos limit))
       (end (s03-embedding-scan-cursor (1+ lane) pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (token (car (s03-saved-scalar-words t prior))))
    (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 9 token)
                  (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-embedding-activation-prefix-matches-p lane prior token ram tape))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-embedding-activation-prefix-matches-p (1+ lane) next token ram tape))))
  :hints (("Goal"
           :use ((:instance s03-matching-the-embedding-prefix-witness-establishes-the-universal-bank-relation
                            (count (1+ lane))
                            (saved (s03-service-state-after-pins pins prior (s260-source-configuration)))
                            (token (car (s03-saved-scalar-words t prior))))
                 s03-a-live-embedding-lane-advances-to-the-next-row-or-the-first-sum-instruction
                 stories260k-fit03-eight-released-embedding-clocks-write-the-exact-trained-activation-and-advance-the-lane
                 (:instance s03-embedding-activation-prefix-matches-p-necc
                            (count lane) (saved prior) (token (car (s03-saved-scalar-words t prior)))
                            (probe (s03-embedding-activation-prefix-matches-p-witness
                                     (1+ lane) (s03-service-state-after-pins pins prior (s260-source-configuration))
                                     (car (s03-saved-scalar-words t prior)) ram tape)))
                 (:instance stories260k-fit03-the-complete-embedding-slot-preserves-the-token-and-every-other-activation-lane
                            (common (s260-source-configuration))
                            (probe (let ((probe (s03-embedding-activation-prefix-matches-p-witness
                                                 (1+ lane) (s03-service-state-after-pins pins prior (s260-source-configuration))
                                                 (car (s03-saved-scalar-words t prior)) ram tape)))
                                     (if (unsigned-byte-p 6 probe) probe 0)))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defun s03-follow-physical-embedding-rows (n lane pins prior common)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane pins prior)
    (s03-follow-physical-embedding-rows (1- n) (1+ lane) (nthcdr 8 pins)
         (s03-service-state-after-pins (take 8 pins) prior common) common))))

(local (defthm s03-a-nonempty-embedding-scan-uses-eight-pins-and-advances-a-six-bit-lane
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane) (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 8 (* 8 n)) (equal (- (* 8 n) 8) (* 8 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-a-zero-row-embedding-scan-has-an-empty-source-pin-history
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 8 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(defthm stories260k-fit03-the-released-embedding-run-populates-the-reference-activation-lanes-and-holds-the-logical-token
  (b* ((common (s260-source-configuration))
       (entry (s03-embedding-scan-cursor lane pos limit))
       (end (s03-embedding-scan-cursor (+ lane n) pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (token (car (s03-saved-scalar-words t prior))))
    (implies (and (natp n) (natp lane) (<= (+ lane n) 64) (unsigned-byte-p 9 token)
                  (true-listp pins) (equal (len pins) (* 8 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-embedding-activation-prefix-matches-p lane prior token ram tape))
      (and (equal (car (s03-saved-scalar-words t next)) token)
           (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (s03-embedding-activation-prefix-matches-p (+ lane n) next token ram tape))))
  :hints (("Goal" :induct (s03-follow-physical-embedding-rows n lane pins prior (s260-source-configuration))
           :in-theory (union-theories '((:induction s03-follow-physical-embedding-rows)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-nonempty-embedding-scan-uses-eight-pins-and-advances-a-six-bit-lane
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 8) (common (s260-source-configuration)))
                 (:instance s03-one-embedding-row-extends-the-matching-prefix-and-preserves-the-tape-token
                            (pins (take 8 pins)))))
          ("Subgoal *1/1"
           :use (s03-a-zero-row-embedding-scan-has-an-empty-source-pin-history)
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
