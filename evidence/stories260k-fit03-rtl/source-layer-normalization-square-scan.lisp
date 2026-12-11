(in-package "SV")
(include-book "source-layer-normalization-square-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-final-normalization-square-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defund s03-layer-square-scan-cursor (pc lane ell pos limit)
  (if (< lane 64) (list 1 0 pc 0 lane 0 0 ell pos limit)
    (list 1 0 (1+ pc) 0 0 0 0 ell pos limit)))

(local (fgl::def-fgl-thm s03-retirement-in-the-attention-square-scan-advances-the-lane-or-enters-bias
  (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (equal (cadr (s14-progress-row (list 1 0 3 7 lane 0 0 ell pos limit) 91))
           (s03-layer-square-scan-cursor 3 (1+ lane) ell pos limit)))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-retirement-in-the-feed-forward-square-scan-advances-the-lane-or-enters-bias
  (implies (and (unsigned-byte-p 6 lane) (unsigned-byte-p 3 ell)
                (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
    (equal (cadr (s14-progress-row (list 1 0 60 7 lane 0 0 ell pos limit) 91))
           (s03-layer-square-scan-cursor 60 (1+ lane) ell pos limit)))
  :rule-classes nil))

(local (defthmd s03-a-layer-square-scan-row-steps-to-the-next-lane-or-the-bias-instruction
  (implies (and (member-equal pc '(3 60)) (unsigned-byte-p 6 lane)
                (s14-progress-domain (s03-layer-square-scan-cursor pc lane ell pos limit)))
    (and (equal (s03-layer-square-scan-cursor pc lane ell pos limit) (list 1 0 pc 0 lane 0 0 ell pos limit))
         (equal (cadr (s14-progress-row (list 1 0 pc 7 lane 0 0 ell pos limit) 91))
                (s03-layer-square-scan-cursor pc (1+ lane) ell pos limit))))
  :hints (("Goal"
           :use (s03-retirement-in-the-attention-square-scan-advances-the-lane-or-enters-bias
                 s03-retirement-in-the-feed-forward-square-scan-advances-the-lane-or-enters-bias
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-layer-square-scan-cursor pc lane ell pos limit))))
           :in-theory (union-theories '(s03-layer-square-scan-cursor unsigned-byte-p integer-range-p member-equal
                                        len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e expt) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-one-layer-square-row-refines-the-reference-accumulation-and-preserves-the-bank
  (b* ((after (s03-service-state-after-pins pins prior common))
       (entry (s03-layer-square-scan-cursor pc lane ell pos limit))
       (x (acl2::tp-read (list :x lane) ram rom tape))
       (updated (acl2::s14-m1-op :mac sum x x))
       (expected (s03-layer-square-scan-cursor pc (1+ lane) ell pos limit)))
    (implies (and (member-equal pc '(3 60)) (unsigned-byte-p 6 lane) (true-listp pins) (equal (len pins) 8)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (acl2::s14-integer-between sum 0 (* lane 1073741824)))
      (and (equal (nth 0 (s03-normalization-scalars t after)) updated)
           (acl2::s14-integer-between updated 0 (* (1+ lane) 1073741824))
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected)
           (s03-final-normalization-activation-bank-matches-p after ram rom tape))))
  :hints (("Goal"
           :use (s03-a-layer-square-scan-row-steps-to-the-next-lane-or-the-bias-instruction
                 (:instance s03-final-normalization-activation-bank-matches-p-necc (saved prior))
                 (:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior)
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior common) ram rom tape)))
                 (:instance stories260k-fit03-eight-released-layer-square-clocks-accumulate-the-actual-activation-and-preserve-the-bank
                            (probe lane) (x (acl2::tp-read (list :x lane) ram rom tape)))
                 (:instance stories260k-fit03-eight-released-layer-square-clocks-accumulate-the-actual-activation-and-preserve-the-bank
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                     (s03-service-state-after-pins pins prior common) ram rom tape))
                            (x (acl2::tp-read (list :x lane) ram rom tape))))
           :expand ((s03-final-normalization-activation-bank-matches-p
                      (s03-service-state-after-pins pins prior common) ram rom tape))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun s03-follow-the-layer-square-scan (n lane sum pins prior common ram rom tape)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane sum pins prior)
    (let ((x (acl2::tp-read (list :x lane) ram rom tape)))
      (s03-follow-the-layer-square-scan (1- n) (1+ lane) (acl2::s14-m1-op :mac sum x x)
           (nthcdr 8 pins) (s03-service-state-after-pins (take 8 pins) prior common)
           common ram rom tape)))))

(local (defthm s03-a-layer-square-scan-window-uses-eight-pins-per-row-up-to-the-sixty-fourth
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane)
         (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 8 (* 8 n))
         (equal (- (* 8 n) 8) (* 8 (1- n)))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthm s03-the-layer-square-suffix-is-one-reference-square-and-the-fold-of-the-rest
  (let ((reference (acl2::s14-rms-scan (acl2::s14-rms-input-sequence lane n ram rom tape) sum))
        (x (acl2::tp-read (list :x lane) ram rom tape)))
    (equal reference
           (if (zp n) sum
             (acl2::s14-rms-scan (acl2::s14-rms-input-sequence (1+ lane) (1- n) ram rom tape)
                                (acl2::s14-m1-op :mac sum x x)))))
  :hints (("Goal"
           :expand ((acl2::s14-rms-input-sequence lane n ram rom tape))
           :in-theory (e/d (acl2::s14-rms-scan)
                           (acl2::tp-read acl2::s14-m1-op acl2::s14-rms-input-sequence))))
  :rule-classes nil))

(local (defthm s03-a-zero-row-layer-square-scan-has-no-source-clocks
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 8 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(defthm stories260k-fit03-each-released-layer-square-scan-accumulates-the-reference-activation-range-in-the-physical-sum
  (b* ((after (s03-service-state-after-pins pins prior common))
       (entry (s03-layer-square-scan-cursor pc lane ell pos limit))
       (expected (s03-layer-square-scan-cursor pc (+ lane n) ell pos limit))
       (result (acl2::s14-rms-scan (acl2::s14-rms-input-sequence lane n ram rom tape) sum)))
    (implies (and (member-equal pc '(3 60)) (natp n) (natp lane) (<= (+ lane n) 64)
                  (true-listp pins) (equal (len pins) (* 8 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (equal (nth 0 (s03-normalization-scalars t prior)) sum)
                  (acl2::s14-integer-between sum 0 (* lane 1073741824)))
      (and (equal (nth 0 (s03-normalization-scalars t after)) result)
           (acl2::s14-integer-between result 0 (* (+ lane n) 1073741824))
           (equal (s03-pre-head-saved-cursor after) expected)
           (s14-progress-domain expected)
           (s03-final-normalization-activation-bank-matches-p after ram rom tape))))
  :hints (("Goal" :induct (s03-follow-the-layer-square-scan n lane sum pins prior common ram rom tape)
           :in-theory (union-theories '((:induction s03-follow-the-layer-square-scan)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-a-layer-square-scan-window-uses-eight-pins-per-row-up-to-the-sixty-fourth
                 s03-the-layer-square-suffix-is-one-reference-square-and-the-fold-of-the-rest
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length (count 8))
                 (:instance s03-one-layer-square-row-refines-the-reference-accumulation-and-preserves-the-bank
                            (pins (take 8 pins)))))
          ("Subgoal *1/1"
           :use (s03-the-layer-square-suffix-is-one-reference-square-and-the-fold-of-the-rest
                 s03-a-zero-row-layer-square-scan-has-no-source-clocks)
           :in-theory (union-theories '(s03-service-state-after-pins len endp natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:type-prescription len))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
