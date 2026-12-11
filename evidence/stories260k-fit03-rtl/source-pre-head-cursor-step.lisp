(in-package "SV")
(include-book "source-pre-head-cursor-formula"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-projection" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defund s03-pre-head-decoder-words-fit-p (pc pos)
  (let ((decode (s14-progress-decode pc pos)))
    (and (unsigned-byte-p 4 (nth 0 decode))
         (unsigned-byte-p 8 (nth 1 decode))
         (bitp (nth 2 decode))
         (unsigned-byte-p 10 (nth 3 decode))
         (unsigned-byte-p 10 (nth 4 decode))
         (unsigned-byte-p 10 (nth 5 decode))
         (equal (take 6 decode)
                (list (nth 0 decode) (nth 1 decode) (nth 2 decode)
                      (nth 3 decode) (nth 4 decode) (nth 5 decode)))))))

(local (defun s03-check-pre-head-decoder-positions (pc bound)
  (if (zp bound) t
    (and (s03-pre-head-decoder-words-fit-p pc (1- bound))
         (s03-check-pre-head-decoder-positions pc (1- bound))))))

(local (defun s03-check-pre-head-decoder-instructions (bound)
  (if (zp bound) t
    (and (s03-check-pre-head-decoder-positions (1- bound) 128)
         (s03-check-pre-head-decoder-instructions (1- bound))))))

(local (defthmd s03-the-decoder-width-check-covers-every-position-within-its-bound
  (implies (and (natp pos) (< pos (nfix bound)) (s03-check-pre-head-decoder-positions pc bound))
    (s03-pre-head-decoder-words-fit-p pc pos))
  :hints (("Goal" :induct (s03-check-pre-head-decoder-positions pc bound)
           :in-theory (disable s14-progress-decode (s03-pre-head-decoder-words-fit-p))))))

(local (defthmd s03-the-decoder-width-check-covers-every-instruction-within-its-bound
  (implies (and (natp pc) (< pc (nfix bound)) (s03-check-pre-head-decoder-instructions bound))
    (s03-check-pre-head-decoder-positions pc 128))
  :hints (("Goal" :induct (s03-check-pre-head-decoder-instructions bound)
           :in-theory (disable s14-progress-decode s03-check-pre-head-decoder-positions
                              (s03-check-pre-head-decoder-positions))))))

(local (defthmd s03-the-pre-head-decode-width-table-passes-the-complete-enumeration
  (s03-check-pre-head-decoder-instructions 98)
  :hints (("Goal" :in-theory (union-theories '((:e s03-check-pre-head-decoder-instructions))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-the-pre-head-decode-uses-its-expected-six-controller-widths
  (let ((decode (s14-progress-decode pc pos)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos))
      (and (unsigned-byte-p 4 (nth 0 decode))
           (unsigned-byte-p 8 (nth 1 decode))
           (bitp (nth 2 decode))
           (unsigned-byte-p 10 (nth 3 decode))
           (unsigned-byte-p 10 (nth 4 decode))
           (unsigned-byte-p 10 (nth 5 decode))
           (equal (take 6 decode)
                  (list (nth 0 decode) (nth 1 decode) (nth 2 decode)
                        (nth 3 decode) (nth 4 decode) (nth 5 decode))))))
  :hints (("Goal"
           :use (s03-the-pre-head-decode-width-table-passes-the-complete-enumeration
                 (:instance s03-the-decoder-width-check-covers-every-instruction-within-its-bound (bound 98))
                 (:instance s03-the-decoder-width-check-covers-every-position-within-its-bound (bound 128)))
           :in-theory (e/d (s03-pre-head-decoder-words-fit-p unsigned-byte-p integer-range-p)
                           (s14-progress-decode s03-check-pre-head-decoder-instructions
                            s03-check-pre-head-decoder-positions
                            (s03-check-pre-head-decoder-instructions)
                            (s03-check-pre-head-decoder-positions)))))))

(local (defthmd s03-the-quiet-reference-row-is-the-already-proved-controller-formula
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (decode (s14-progress-decode pc pos)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98)
                  (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
                  (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit))
      (equal (s14-progress-row cursor 91)
             (s14-control-expected cursor 1 0 0 0 0
               (nth 0 decode) (nth 1 decode) (nth 2 decode) (nth 3 decode) (nth 4 decode) (nth 5 decode)
               1 1 0 1 1 0 1 0 0))))
  :hints (("Goal"
           :use (s03-the-pre-head-decode-uses-its-expected-six-controller-widths
                 (:instance s14-actual-cursor-advance-and-handshake
                            (busy 1) (fault 0) (rst 1) (clear 0) (start 0) (first 0) (last 0)
                            (op (nth 0 (s14-progress-decode pc pos)))
                            (first-pc (nth 1 (s14-progress-decode pc pos)))
                            (lastp (nth 2 (s14-progress-decode pc pos)))
                            (ni (nth 3 (s14-progress-decode pc pos)))
                            (nj (nth 4 (s14-progress-decode pc pos)))
                            (nk (nth 5 (s14-progress-decode pc pos)))
                            (dr 1) (dv 1) (df 0) (rr 1) (rv 1) (rf 0) (ev 1) (ef 0) (erange 0)))
           :in-theory (union-theories '(s14-progress-row return-last binary-append
                                        car-cons cdr-cons append nth (:e zp) (:e binary-+) (:e logbit) (:e bitp)
                                        (:e unsigned-byte-p) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-clean-constants-agree-with-the-original-pre-head-cut
  (s260-binding-agrees-p *s03-clean-pre-head-overrides*
    (pairlis$ *s03-core-launch-keys*
      (s03-clean-pre-head-controller-inputs cursor decode first last-pos start)))
  :hints (("Goal"
           :in-theory (enable s03-clean-pre-head-controller-inputs s260-binding-agrees-p
                              svex-env-lookup svex-env-fastlookup)))))

(local (defthmd s03-the-measured-cut-and-its-clean-specialization-give-the-same-cursor
  (let ((env (pairlis$ *s03-core-launch-keys*
                (s03-clean-pre-head-controller-inputs cursor decode first last-pos start))))
    (equal (svexlist-eval *s03-launch-cursor-equations* env)
           (svexlist-eval *s03-clean-pre-head-cursor-equations* env)))
  :hints (("Goal"
           :use (s03-the-clean-constants-agree-with-the-original-pre-head-cut
                 (:instance s260-specialized-expressions-denote
                            (xs *s03-launch-cursor-equations*) (bindings *s03-clean-pre-head-overrides*)
                            (env (pairlis$ *s03-core-launch-keys*
                                   (s03-clean-pre-head-controller-inputs cursor decode first last-pos start)))))
           :in-theory (union-theories '((:e s260-specialize-expressions))
                                      (theory 'minimal-theory))))))

(local (defthm s03-a-progress-row-fits-the-counters-in-its-decoded-loop-and-tape
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (< i (nth 3 (s14-progress-decode pc pos)))
         (< j (nth 4 (s14-progress-decode pc pos)))
         (< k (nth 5 (s14-progress-decode pc pos)))
         (< ell 5) (<= pos limit)
         (implies (<= 90 pc) (equal pos limit))))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthm s03-the-clean-cursor-cut-uses-only-the-first-six-decoded-fields
  (equal (s03-clean-pre-head-controller-inputs cursor decode first last-pos start)
         (s03-clean-pre-head-controller-inputs cursor
           (list (nth 0 decode) (nth 1 decode) (nth 2 decode)
                 (nth 3 decode) (nth 4 decode) (nth 5 decode) 0)
           first last-pos start))
  :hints (("Goal" :in-theory (enable s03-clean-pre-head-controller-inputs nth)))
  :rule-classes nil))

(local (defthmd s03-a-defined-program-counter-is-natural
  (implies (unsigned-byte-p 8 pc) (natp pc))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p natp)))))

(local (defthmd s03-released-fit03-controller-has-the-shared-pre-head-successor
  (let* ((cursor (list 1 0 pc age i j k ell pos limit))
         (decode (s14-progress-decode pc pos))
         (row (s14-progress-row cursor 91))
         (controls (car row))
         (model (cadr row)))
    (implies (and (unsigned-byte-p 8 pc) (< pc 98)
                  (unsigned-byte-p 7 age) (unsigned-byte-p 10 i)
                  (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (s14-progress-domain cursor))
      (and (equal (svexlist-eval *s03-launch-cursor-equations*
                                  (pairlis$ *s03-core-launch-keys*
                                    (s03-clean-pre-head-controller-inputs cursor decode first last-pos start)))
                  (s03-cursor-in-launch-field-order model))
           (equal (nth 1 model) 0) (equal (nth 9 model) limit)
           (true-listp model) (equal (len model) 10)
           (equal (nth 4 controls) 0) (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))))
  :hints (("Goal"
           :use (s03-a-defined-program-counter-is-natural
                 s03-a-progress-row-fits-the-counters-in-its-decoded-loop-and-tape
                 s03-the-pre-head-decode-uses-its-expected-six-controller-widths
                 s03-the-quiet-reference-row-is-the-already-proved-controller-formula
                 (:instance s03-the-ready-reference-formula-advances-without-fault-or-done-in-the-pre-head-region
                            (op (nth 0 (s14-progress-decode pc pos)))
                            (block-first (nth 1 (s14-progress-decode pc pos)))
                            (lastp (nth 2 (s14-progress-decode pc pos)))
                            (ni (nth 3 (s14-progress-decode pc pos)))
                            (nj (nth 4 (s14-progress-decode pc pos)))
                            (nk (nth 5 (s14-progress-decode pc pos))))
                 (:instance s03-source-pre-head-transition-denotes-the-reference-controller-formula
                            (op (nth 0 (s14-progress-decode pc pos)))
                            (block-first (nth 1 (s14-progress-decode pc pos)))
                            (lastp (nth 2 (s14-progress-decode pc pos)))
                            (ni (nth 3 (s14-progress-decode pc pos)))
                            (nj (nth 4 (s14-progress-decode pc pos)))
                            (nk (nth 5 (s14-progress-decode pc pos))))
                 (:instance s03-the-clean-cursor-cut-uses-only-the-first-six-decoded-fields
                            (cursor (list 1 0 pc age i j k ell pos limit))
                            (decode (s14-progress-decode pc pos)))
                 (:instance s03-the-measured-cut-and-its-clean-specialization-give-the-same-cursor
                            (cursor (list 1 0 pc age i j k ell pos limit))
                            (decode (s14-progress-decode pc pos))))
           :in-theory (union-theories '(natp (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-clean-pre-head-cursor-inputs-follow-from-the-measured-core-contacts
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) cursor)
                (equal (car cursor) 1)
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decode)
                (equal (s03-head-contact "rst_n" pre) 1)
                (equal (s03-head-contact "cancel" pre) 0)
                (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                (equal (s03-measured-paths '(("core" . "live")) pre) '(1))
                (equal (s03-measured-paths '(("core" . "final_age")) pre)
                       (list (if (equal (nth 3 cursor) (if (member-equal (car decode) '(9 11)) 127 7)) 1 0))))
    (equal (s03-measured-paths *s03-core-launch-inputs* pre)
           (s03-clean-pre-head-controller-inputs
             cursor decode
             (s03-head-contact "first_pos" pre) (s03-head-contact "last_pos" pre) (s03-head-contact "start" pre))))
  :hints (("Goal" :in-theory (enable s03-measured-paths s03-head-contact s03-clean-pre-head-controller-inputs)))))

(local (defthmd s03-the-working-cursor-words-include-busy-fault-age-and-tape-position
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) cursor)
    (and (equal (s03-head-contact "pc" pre) (nth 2 cursor))
         (equal (s03-head-contact "pos" pre) (nth 8 cursor))
         (equal (s03-measured-paths *s03-core-park-live-paths* pre)
                (list (s03-head-contact "rst_n" pre) (car cursor)
                      (s03-head-contact "cancel" pre) (nth 1 cursor)))))
  :hints (("Goal" :in-theory (enable s03-head-contact s03-measured-paths)))))

(local (defthmd s03-the-current-instruction-and-saved-age-supply-the-retirement-cut
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre) cursor)
                (equal (s03-measured-paths *s03-service-head-decode-output-paths* pre) decode))
    (equal (s03-measured-paths *s03-pre-head-retirement-inputs* pre) (list (nth 3 cursor) (car decode))))
  :hints (("Goal" :in-theory (enable s03-measured-paths)))))

(defthmd s03-a-released-pre-head-clock-uses-the-clean-inputs-from-the-reference-decoder
  (b* (((mv & pre &) (s03-work-edge env))
       (cursor (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre))
       (pc (nth 2 cursor))
       (pos (nth 8 cursor)))
    (implies (and (equal (car cursor) 1) (equal (nth 1 cursor) 0)
                  (unsigned-byte-p 8 pc) (< pc 98) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 (nth 3 cursor))
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (equal (s03-measured-paths *s03-core-launch-inputs* pre)
             (s03-clean-pre-head-controller-inputs cursor (s14-progress-decode pc pos)
               (s03-head-contact "first_pos" pre) (s03-head-contact "last_pos" pre) (s03-head-contact "start" pre)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-observed-pre-head-decoder-selects-the-reference-opcode-loop-and-weight-mode
                 (:instance s03-the-working-cursor-words-include-busy-fault-age-and-tape-position
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (cursor (s03-measured-paths *s03-pre-head-saved-cursor-paths* (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-current-instruction-and-saved-age-supply-the-retirement-cut
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (cursor (s03-measured-paths *s03-pre-head-saved-cursor-paths* (mv-nth 1 (s03-work-edge env))))
                            (decode (s03-measured-paths *s03-service-head-decode-output-paths* (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-the-pre-head-decode-uses-its-expected-six-controller-widths
                            (pc (s03-head-contact "pc" (mv-nth 1 (s03-work-edge env))))
                            (pos (s03-head-contact "pos" (mv-nth 1 (s03-work-edge env)))))
                 (:instance stories260k-fit03-a-released-busy-core-without-a-fault-is-live-and-retires-at-the-decoded-slot-age
                            (age (nth 3 (s03-measured-paths *s03-pre-head-saved-cursor-paths* (mv-nth 1 (s03-work-edge env)))))
                            (op (car (s03-measured-paths *s03-service-head-decode-output-paths* (mv-nth 1 (s03-work-edge env))))))
                 (:instance s03-clean-pre-head-cursor-inputs-follow-from-the-measured-core-contacts
                            (pre (mv-nth 1 (s03-work-edge env)))
                            (cursor (s03-measured-paths *s03-pre-head-saved-cursor-paths* (mv-nth 1 (s03-work-edge env))))
                            (decode (s03-measured-paths *s03-service-head-decode-output-paths* (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(s03-head-contact s03-measured-paths nth car-cons cdr-cons
                                        default-car default-cdr (:e unsigned-byte-p) (:e zp) (:e svar) (:e equal))
                                      (theory 'minimal-theory)))))

(local (defthm s03-a-defined-ten-word-cursor-is-reconstructed-by-its-projections
  (implies (and (true-listp cursor) (equal (len cursor) 10))
    (equal (list (car cursor) (nth 1 cursor) (nth 2 cursor) (nth 3 cursor) (nth 4 cursor)
                 (nth 5 cursor) (nth 6 cursor) (nth 7 cursor) (nth 8 cursor) (nth 9 cursor))
           cursor))
    :hints (("Goal"
           :use s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
           :in-theory (union-theories '(s03-cursor-in-reference-field-order s03-cursor-in-launch-field-order
                                        nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthm s03-a-progress-cursor-list-has-the-canonical-word-widths
  (implies (s14-progress-domain (list busy fault pc age i j k ell pos limit))
    (and (equal busy 1) (equal fault 0)
         (unsigned-byte-p 8 pc) (unsigned-byte-p 7 age)
         (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
         (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list busy fault pc age i j k ell pos limit)))
           :in-theory (union-theories '(nth car-cons cdr-cons (:e zp) (:e binary-+) eql)
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(defthmd s03-a-progress-cursor-has-the-canonical-word-widths
  (implies (and (s14-progress-domain cursor) (true-listp cursor) (equal (len cursor) 10))
    (and (equal (car cursor) 1) (equal (nth 1 cursor) 0)
         (unsigned-byte-p 8 (nth 2 cursor)) (unsigned-byte-p 7 (nth 3 cursor))
         (unsigned-byte-p 10 (nth 4 cursor)) (unsigned-byte-p 10 (nth 5 cursor))
         (unsigned-byte-p 10 (nth 6 cursor)) (unsigned-byte-p 3 (nth 7 cursor))
         (unsigned-byte-p 7 (nth 8 cursor)) (unsigned-byte-p 7 (nth 9 cursor))))
  :hints (("Goal"
           :use (s03-a-defined-ten-word-cursor-is-reconstructed-by-its-projections
                 (:instance s03-a-progress-cursor-list-has-the-canonical-word-widths
                            (busy (car cursor)) (fault (nth 1 cursor)) (pc (nth 2 cursor))
                            (age (nth 3 cursor)) (i (nth 4 cursor)) (j (nth 5 cursor))
                            (k (nth 6 cursor)) (ell (nth 7 cursor)) (pos (nth 8 cursor)) (limit (nth 9 cursor))))
           :in-theory (theory 'minimal-theory))))

(local (defthm s03-two-ten-word-cursors-with-the-same-launch-fields-and-fault-are-identical
  (implies (and (true-listp a) (true-listp b) (equal (len a) 10) (equal (len b) 10)
                (equal (s03-cursor-in-launch-field-order a) (s03-cursor-in-launch-field-order b))
                (equal (nth 1 a) (nth 1 b)))
    (equal a b))
  :hints (("Goal"
           :use ((:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor a))
                 (:instance s03-the-launch-fields-and-fault-reconstruct-the-ten-word-working-cursor
                            (cursor b)))
           :in-theory (union-theories '(s03-cursor-in-reference-field-order)
                                      (theory 'minimal-theory))))
  :rule-classes nil))

(local (defthmd s03-the-clean-transition-on-a-saved-pre-head-cursor-matches-the-reference-step
  (let* ((cursor (s03-pre-head-saved-cursor prior))
         (pc (nth 2 cursor))
         (pos (nth 8 cursor))
         (reference-row (s14-progress-row cursor 91))
         (controls (car reference-row))
         (model (cadr reference-row)))
    (implies (and (s14-progress-domain cursor) (equal (car cursor) 1) (equal (nth 1 cursor) 0) (< pc 98))
      (and (equal (svexlist-eval *s03-launch-cursor-equations*
                       (pairlis$ *s03-core-launch-keys*
                         (s03-clean-pre-head-controller-inputs cursor (s14-progress-decode pc pos) first last-pos start)))
                  (s03-cursor-in-launch-field-order model))
           (equal (nth 1 model) 0) (equal (nth 9 model) (nth 9 cursor))
           (equal (len model) 10) (true-listp model)
           (equal (nth 4 controls) 0) (equal (nth 5 controls) 0) (equal (nth 6 controls) 0))))
  :hints (("Goal"
           :use (s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 (:instance s03-a-defined-ten-word-cursor-is-reconstructed-by-its-projections
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-released-fit03-controller-has-the-shared-pre-head-successor
                            (pc (nth 2 (s03-pre-head-saved-cursor prior)))
                            (age (nth 3 (s03-pre-head-saved-cursor prior)))
                            (i (nth 4 (s03-pre-head-saved-cursor prior)))
                            (j (nth 5 (s03-pre-head-saved-cursor prior)))
                            (k (nth 6 (s03-pre-head-saved-cursor prior)))
                            (ell (nth 7 (s03-pre-head-saved-cursor prior)))
                            (pos (nth 8 (s03-pre-head-saved-cursor prior)))
                            (limit (nth 9 (s03-pre-head-saved-cursor prior)))))
           :in-theory (theory 'minimal-theory)))))

(defthm stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (cursor (s03-pre-head-saved-cursor prior))
       ((list busy fault pc & & & & & & &) cursor))
    (implies (and (s14-progress-domain cursor) (equal busy 1) (equal fault 0) (< pc 98)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0)))
      (let* ((row (s14-progress-row cursor 91)) (controls (car row)))
        (and (equal (s03-pre-head-saved-cursor next) (cadr row))
             (equal (nth 9 (s03-pre-head-saved-cursor next)) (nth 9 cursor))
             (equal (nth 4 controls) 0) (equal (nth 5 controls) 0) (equal (nth 6 controls) 0)))))
  :hints (("Goal"
           :use (s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                 s03-the-source-launch-projection-of-each-successor-is-the-actual-observed-controller-step
                 s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                 stories260k-fit03-the-saved-core-fault-holds-on-released-edges-with-quiet-fault-checks
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (s03-pre-head-saved-cursor prior)))
                 (:instance s03-a-released-pre-head-clock-uses-the-clean-inputs-from-the-reference-decoder
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-the-clean-transition-on-a-saved-pre-head-cursor-matches-the-reference-step
                            (first (s03-head-contact "first_pos" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (last-pos (s03-head-contact "last_pos" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (start (s03-head-contact "start" (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))))
                 (:instance s03-two-ten-word-cursors-with-the-same-launch-fields-and-fault-are-identical
                            (a (s03-pre-head-saved-cursor (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (b (cadr (s14-progress-row (s03-pre-head-saved-cursor prior) 91))))
                 (:instance s03-the-saved-working-cursor-projects-to-the-existing-launch-and-fault-words
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common))))))
           :in-theory (union-theories '(s03-core-launch-cut nth (:e zp) (:e binary-+) (:e nfix)
                                        mv-nth car-cons cdr-cons)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
