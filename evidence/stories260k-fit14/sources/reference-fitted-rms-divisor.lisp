(in-package "ACL2")
(include-book "reference-fitted-rms-engine" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom)
                         tp-run-plan tp-run-block tp-count tp-read tp-write tp-decode tp-transaction
                         s14-reference-span s14-run-token-prefix s14-reset-layer-entry
                         m5d-computational-prefix-at-site (tau-system))))

(local
 (defthmd m5d-rms-divider-selects-the-literal-gain-and-normalization-block
  (implies (and (member-equal pc '(8 65 96)) (implies (equal pc 96) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc)) (plan (tp-rms gain :x 64 ell pos)))
      (and (equal (m5d-source-block pc ell pos) (cadddr plan))
           (equal (take (car (m5d-layout pc)) (m5d-region-blocks pc ell pos))
                  (append (m5d-site-rms-region-prefix pc ell pos) (take 3 plan))))))
  :hints (("Goal" :cases ((equal pc 8) (equal pc 65) (equal pc 96))
    :in-theory (enable m5d-site-rms-gain m5d-site-rms-region-prefix m5d-source-block
               m5d-layout m5d-local-blocks m5d-region-blocks m5d-source-region
               tp-position tp-layer tp-head tp-rms tp-project tp-rope tp-attend tp-block
               nth nthcdr take)
    :do-not-induct t))))

(local
 (defthmd m5d-exact-rms-divide-prefix-follows-the-first-three-original-rms-blocks
  (implies (and (member-equal pc '(8 65 96)) (natp pos) (implies (equal pc 96) (equal ell 0)))
    (let* ((gain (m5d-site-rms-gain pc))
           (plan (tp-rms gain :x 64 ell pos)) (rom (stories260k-fixed-rom))
           (entry (s14-reached-rms-entry gain ell pos tape)))
      (equal (m5d-computational-prefix-at-site pc index ell pos rom tape)
             (s14-reference-span index 0 (cadddr plan)
                     (tp-run-plan (take 3 plan) entry rom tape) rom tape))))
  :hints (("Goal"
    :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region
                     (rom (stories260k-fixed-rom)))
           m5d-rms-divider-selects-the-literal-gain-and-normalization-block)
    :in-theory (e/d (m5d-site-rms-gain m5d-site-rms-region-prefix s14-reached-rms-entry
                    s14-m1-layer-state m5d-run-plan-append)
                  (m5d-layout m5d-region-blocks m5d-source-block tp-layer tp-rms take))
    :do-not-induct t))))

(local
 (defthm m5d-rms-divisor-observes-an-exact-key-update
   (equal (tp-get k (put-assoc-equal h v s)) (if (equal k h) v (tp-get k s)))
   :hints (("Goal" :induct (put-assoc-equal h v s) :in-theory (enable tp-get)))))

(local
 (defthmd m5d-tp-read-den-frames-a-distinct-scalar-or-array-store
  (implies (not (equal (car (last dst)) :den))
    (equal (tp-read '(:den) (tp-write dst value ram) rom tape)
           (tp-read '(:den) ram rom tape)))
  :hints (("Goal" :in-theory (e/d (tp-read tp-write) (tp-get))
                   :do-not-induct t))))

(local
 (defthmd m5d-normalization-instructions-do-not-write-the-divisor
  (implies (natp index)
    (let* ((block (cadddr (tp-rms gain :x 64 ell pos)))
           (tx (tp-transaction (tp-decode block index) ram rom tape)))
      (not (equal (car (last (nth 2 tx))) :den))))
  :hints (("Goal" :cases ((equal (mod (nfix index) 4) 0) (equal (mod (nfix index) 4) 1)
                           (equal (mod (nfix index) 4) 2) (equal (mod (nfix index) 4) 3))
    :in-theory (e/d (tp-rms tp-block tp-decode tp-product tp-transaction
                          tp-loop-env tp-address tp-index tp-indices tp-args)
                     (mod floor))
    :do-not-induct t))))

(local
 (defthmd m5d-every-rms-gain-partial-prefix-preserves-its-divisor
  (implies (natp index)
    (let ((block (cadddr (tp-rms gain :x 64 ell pos))))
      (equal (tp-read '(:den) (s14-reference-span n index block ram rom tape) rom tape)
             (tp-read '(:den) ram rom tape))))
  :hints (("Goal" :induct (s14-reference-span n index (cadddr (tp-rms gain :x 64 ell pos)) ram rom tape)
    :in-theory (enable s14-reference-span m5d-tp-read-den-frames-a-distinct-scalar-or-array-store
                       m5d-normalization-instructions-do-not-write-the-divisor))
    ("Subgoal *1/2" :use (m5d-normalization-instructions-do-not-write-the-divisor)))))

(defthmd m5d-original-reached-rms-divider-gets-a-strictly-positive-denominator
 (implies (and (member-equal pc '(8 65 96)) (natp pos) (implies (equal pc 96) (equal ell 0)))
    (let* ((rom (stories260k-fixed-rom))
           (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
      (posp (tp-read '(:den) ram rom tape))))
 :hints (("Goal"
    :use (m5d-exact-rms-divide-prefix-follows-the-first-three-original-rms-blocks
          (:instance m5d-every-rms-gain-partial-prefix-preserves-its-divisor
              (gain (m5d-site-rms-gain pc)) (n index) (index 0)
              (ram (tp-run-plan (take 3 (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos))
                               (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape) (stories260k-fixed-rom) tape))
              (rom (stories260k-fixed-rom)))
          (:instance s14-rms-den-read-from-arbitrary-initial-scratch
              (gain (m5d-site-rms-gain pc)) (ram (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape))
              (rom (stories260k-fixed-rom))))
   :in-theory (disable s14-rms-scan s14-rms-input-sequence s14-reached-rms-entry tp-rms
                       tp-run-plan take s14-reference-span m5d-site-rms-gain)
   :do-not-induct t)))

; The normalization loop leaves the root in :den throughout the divide block.
(defthmd m5d-original-rms-divider-denominator-is-the-trained-root
  (let* ((rom (stories260k-fixed-rom))
         (gain (m5d-site-rms-gain pc))
         (entry (s14-reached-rms-entry gain ell pos tape))
         (xs (s14-rms-input-sequence 0 64 entry rom tape))
         (rad (s14-m1-op :mac 10737 (s14-rms-scan xs 0) 256))
         (ram (m5d-computational-prefix-at-site pc index ell pos rom tape)))
    (implies (and (member-equal pc '(8 65 96))
                  (natp ell) (natp pos) (< pos 128)
                  (implies (equal pc 96) (equal ell 0)))
      (and (posp rad)
           (unsigned-byte-p 45 rad)
           (equal (tp-read '(:den) ram rom tape)
                  (s14-m1-op :isqrt rad 0 0)))))
  :hints (("Goal"
    :use (m5d-exact-rms-divide-prefix-follows-the-first-three-original-rms-blocks
          (:instance m5d-every-rms-gain-partial-prefix-preserves-its-divisor
            (gain (m5d-site-rms-gain pc)) (n index) (index 0)
            (ram (tp-run-plan (take 3 (tp-rms (m5d-site-rms-gain pc) :x 64 ell pos))
                   (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape)
                   (stories260k-fixed-rom) tape))
            (rom (stories260k-fixed-rom)))
          (:instance s14-rms-den-read-from-arbitrary-initial-scratch
            (gain (m5d-site-rms-gain pc)) (rom (stories260k-fixed-rom))
            (ram (s14-reached-rms-entry (m5d-site-rms-gain pc) ell pos tape)))
          (:instance s14-reached-rms-square-accumulator-radicand-and-gain-fit-for-all-three-rms-sites
            (gain (m5d-site-rms-gain pc)) (q 0)))
    :in-theory (union-theories '(m5d-site-rms-gain member-equal (:e member-eq)
          (:e <) (:e equal) (:e natp) (:e car) (:e cdr) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
