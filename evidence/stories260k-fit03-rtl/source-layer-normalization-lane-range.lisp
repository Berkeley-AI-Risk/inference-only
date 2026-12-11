(in-package "SV")
(include-book "source-layer-normalization-one-lane"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-layer-gain-scan-cursor (pc lane ell pos limit)
  (if (< lane 64) (list 1 0 pc 0 lane 0 0 ell pos limit)
    (list 1 0 (+ pc 4) 0 0 0 0 ell pos limit)))

(local (defthmd s03-a-live-layer-gain-lane-advances-the-scan-or-enters-the-next-block
  (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 6 lane))
    (and (equal (s03-layer-gain-scan-cursor pc lane ell pos limit)
                (list 1 0 pc 0 lane 0 0 ell pos limit))
         (equal (s03-layer-rms-saturation-successor (+ 3 pc) lane ell pos limit)
                (s03-layer-gain-scan-cursor pc (1+ lane) ell pos limit))))
  :hints (("Goal"
           :in-theory (enable s03-layer-gain-scan-cursor s03-layer-rms-saturation-successor
                              unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(local (defthmd s03-one-layer-gain-row-preserves-agreement-for-the-entire-activation-bank
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 lane 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior))))
    (implies (and (member-equal pc '(6 63)) (unsigned-byte-p 6 lane) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 152)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (signed-byte-p 48 den) (posp den))
      (s03-final-normalization-activation-bank-matches-p next ram rom tape)))
  :hints (("Goal"
           :expand ((s03-final-normalization-activation-bank-matches-p
                     (s03-service-state-after-pins pins prior (s260-source-configuration))
                     ram (acl2::stories260k-fixed-rom) tape))
           :use ((:instance s03-final-normalization-activation-bank-matches-p-necc
                            (saved prior) (rom (acl2::stories260k-fixed-rom))
                            (lane (s03-final-normalization-activation-bank-matches-p-witness
                                   (s03-service-state-after-pins pins prior (s260-source-configuration))
                                   ram (acl2::stories260k-fixed-rom) tape)))
                 (:instance stories260k-fit03-152-released-layer-normalization-clocks-compute-the-reference-lane-and-preserve-the-other-words
                            (probe (s03-final-normalization-activation-bank-matches-p-witness
                                    (s03-service-state-after-pins pins prior (s260-source-configuration))
                                    ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defun s03-follow-layer-gain-rows (n lane pins prior)
  (declare (xargs :measure (nfix n)))
  (if (zp n) (list lane pins prior)
    (s03-follow-layer-gain-rows (1- n) (1+ lane) (nthcdr 152 pins)
      (s03-service-state-after-pins (take 152 pins) prior (s260-source-configuration))))))

(local (defthm s03-an-incomplete-layer-gain-window-begins-with-a-live-lane-and-its-152-clocks
  (implies (and (natp n) (< 0 n) (natp lane) (<= (+ lane n) 64))
    (and (unsigned-byte-p 6 lane)
         (natp (1- n)) (natp (1+ lane))
         (equal (+ (1+ lane) (1- n)) (+ lane n))
         (<= 152 (* 152 n)) (equal (- (* 152 n) 152) (* 152 (1- n)))
         (implies (integerp probe)
           (iff (and (<= lane probe) (< probe (+ lane n)))
                (or (equal probe lane)
                    (and (<= (+ 1 lane) probe) (< probe (+ (1+ lane) (1- n)))))))))
  :hints (("Goal"
           :in-theory (enable unsigned-byte-p integer-range-p)
           :cases ((integerp probe))))
  :rule-classes nil))

(local (defthm s03-an-empty-layer-gain-window-uses-no-pins
  (implies (and (natp n) (zp n) (true-listp pins) (equal (len pins) (* 152 n)))
    (and (equal n 0) (equal pins nil)))
  :hints (("Goal" :cases ((consp pins)) :in-theory (enable len zp natp) :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-a-layer-gain-probe-is-a-natural-lane-index
  (implies (unsigned-byte-p 6 probe) (and (natp probe) (< probe 64)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(defthmd s03-a-released-layer-gain-window-computes-exactly-its-normalized-reference-lanes
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (s03-layer-gain-scan-cursor pc lane ell pos limit))
       (end (s03-layer-gain-scan-cursor pc (+ lane n) ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (den (nth 1 (s03-normalization-scalars t prior)))
       (x (acl2::tp-read (list :x probe) ram rom tape))
       (gain (acl2::tp-read (list :rom (s03-layer-rms-gain-bank pc) ell 0 probe) ram rom tape)))
    (implies (and (member-equal pc '(6 63)) (natp n) (natp lane) (<= (+ lane n) 64)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) (* 152 n))
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (signed-byte-p 48 den) (posp den) (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (equal (s03-physical-final-normalization-word probe next)
                  (if (and (<= lane probe) (< probe (+ lane n)))
                      (loghead 16 (acl2::s14-rms-gained-coordinate x gain den))
                    (s03-physical-final-normalization-word probe prior))))))
  :hints (("Goal"
           :induct (s03-follow-layer-gain-rows n lane pins prior)
           :in-theory (union-theories '((:induction s03-follow-layer-gain-rows)
                                        len endp natp acl2::fix acl2::unicity-of-0
                                        (:e <) (:e zp) (:e binary-+) (:e binary-*) (:e unary--)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/2"
           :use (s03-an-incomplete-layer-gain-window-begins-with-a-live-lane-and-its-152-clocks
                 s03-a-layer-gain-probe-is-a-natural-lane-index
                 s03-a-live-layer-gain-lane-advances-the-scan-or-enters-the-next-block
                 (:instance s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
                            (count 152) (common (s260-source-configuration)))
                 (:instance s03-one-layer-gain-row-preserves-agreement-for-the-entire-activation-bank
                            (pins (take 152 pins)))
                 (:instance stories260k-fit03-152-released-layer-normalization-clocks-compute-the-reference-lane-and-preserve-the-other-words
                            (pins (take 152 pins)))))
          ("Subgoal *1/1"
           :use s03-an-empty-layer-gain-window-uses-no-pins
           :in-theory (union-theories '(s03-service-state-after-pins endp len natp acl2::fix acl2::unicity-of-0
                                        acl2::commutativity-of-+ (:e <) (:e zp) (:e binary-+) (:e binary-*)
                                        (:type-prescription len))
                                      (theory 'minimal-theory)))))

(defthm stories260k-fit03-the-64-layer-gain-rows-agree-with-the-exact-reference-gain-block
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       (entry (list 1 0 pc 0 0 0 0 ell pos limit))
       (end (list 1 0 (+ pc 4) 0 0 0 0 ell pos limit))
       (next (s03-service-state-after-pins pins prior common))
       (gain (s03-layer-rms-gain-bank pc))
       (den (acl2::tp-read '(:den) ram rom tape))
       (block (cadddr (acl2::tp-rms gain :x 64 ell pos)))
       (model (acl2::tp-run-block (acl2::tp-count block) block ram rom tape)))
    (implies (and (member-equal pc '(6 63)) (s14-progress-domain entry)
                  (equal (s03-pre-head-saved-cursor prior) entry)
                  (true-listp pins) (equal (len pins) 9728)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common)
                  (s03-final-normalization-activation-bank-matches-p prior ram rom tape)
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                  (equal (nth 1 (s03-normalization-scalars t prior)) den)
                  (signed-byte-p 48 den) (posp den) (unsigned-byte-p 6 probe))
      (and (equal (s03-pre-head-saved-cursor next) end) (s14-progress-domain end)
           (equal (nth 1 (s03-normalization-scalars t next)) den)
           (equal (acl2::tp-read '(:den) model rom tape) den)
           (s03-final-normalization-activation-bank-matches-p next ram rom tape)
           (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next))
           (equal (s03-physical-final-normalization-word probe next)
                  (loghead 16 (acl2::tp-read (list :n probe) model rom tape))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-layer-gain-window-computes-exactly-its-normalized-reference-lanes
                            (n 64) (lane 0))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 0 0 0 0 ell pos limit)))
                 (:instance acl2::s14-real-rms-gain-block-produces-64-a16-reference-coordinates
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::ram ram) (acl2::tape tape)
                            (acl2::gain (s03-layer-rms-gain-bank pc))
                            (acl2::ell ell) (acl2::pos pos) (acl2::q probe)))
           :in-theory (union-theories '(s03-layer-gain-scan-cursor acl2::s14-rms-gained-word
                                        unsigned-byte-p integer-range-p natp len true-listp nth car-cons cdr-cons
                                        (:e <) (:e equal) (:e natp) (:e expt) (:e zp) (:e binary-+) (:e binary-*))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
