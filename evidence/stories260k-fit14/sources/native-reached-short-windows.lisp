(in-package "SV")
(include-book "native-reached-iterative-windows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-fast-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-product-writeback" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defconst *s14-reached-short-sites*
  (append *s14-fast-certified-sites* *s14-native-product-clock-sites*))

(local (defun s14-reached-short-decode-check-sites (pcs pos forbidden)
  (if (endp pcs) t
    (and (not (member-equal (car (s14-progress-decode (car pcs) pos)) forbidden))
         (s14-reached-short-decode-check-sites (cdr pcs) pos forbidden)))))

(local (defun s14-reached-short-decode-check-positions (positions pcs forbidden)
  (if (zp positions) t
    (and (s14-reached-short-decode-check-positions (1- positions) pcs forbidden)
         (s14-reached-short-decode-check-sites pcs (1- positions) forbidden)))))

(local (defthmd s14-reached-short-decode-position-was-checked
  (implies (and (natp pos) (natp positions) (< pos positions)
                (s14-reached-short-decode-check-positions positions pcs forbidden))
    (s14-reached-short-decode-check-sites pcs pos forbidden))
  :hints (("Goal" :induct (s14-reached-short-decode-check-positions positions pcs forbidden)
    :in-theory (e/d (s14-reached-short-decode-check-positions)
                    (s14-reached-short-decode-check-sites s14-progress-decode member-equal
                     acl2::member-of-cons))))))

(local (defthmd s14-reached-short-decode-site-was-checked
  (implies (and (member-equal pc pcs) (s14-reached-short-decode-check-sites pcs pos forbidden))
    (not (member-equal (car (s14-progress-decode pc pos)) forbidden)))
  :hints (("Goal" :induct (len pcs)
    :in-theory (e/d (member-equal s14-reached-short-decode-check-sites) (s14-progress-decode))))))

(local (defthmd s14-reached-short-sites-decode-to-noniterative-operations
  (implies (and (member-equal pc *s14-reached-short-sites*) (natp pos) (< pos 128))
    (not (member-equal (car (s14-progress-decode pc pos)) '(9 11))))
  :hints (("Goal"
    :use ((:instance s14-reached-short-decode-position-was-checked (positions 128)
                     (pcs *s14-reached-short-sites*) (forbidden '(9 11)))
          (:instance s14-reached-short-decode-site-was-checked
                     (pcs *s14-reached-short-sites*) (forbidden '(9 11))))
    :in-theory (union-theories '((:e s14-reached-short-decode-check-positions) (:e natp))
      (theory 'minimal-theory))
    :do-not-induct t))))

(defthmd s14-reached-product-site-does-not-issue-an-exp-request
  (implies (and (member-equal pc *s14-native-product-clock-sites*)
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (not (equal (car (s14-progress-decode pc pos)) 2)))
  :hints (("Goal"
    :use ((:instance s14-reached-short-decode-position-was-checked (positions 128)
                     (pcs *s14-native-product-clock-sites*) (forbidden '(2)))
          (:instance s14-reached-short-decode-site-was-checked
                     (pcs *s14-native-product-clock-sites*) (forbidden '(2))))
    :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p
       natp (:e s14-reached-short-decode-check-positions) member-equal
       nth (:e zp) (:e expt) (:e equal) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-short-site-has-an-eight-clock-original-slot
  (implies (and (member-equal pc *s14-reached-short-sites*)
                (s14-progress-domain (list 1 0 pc age i j k ell pos limit)))
    (and (natp pc) (natp age) (< age 8) (equal (acl2::m5d-pc-slot pc ell pos) 8)
         (not (member-equal (car (s14-progress-decode pc pos)) '(9 11)))))
  :hints (("Goal"
    :use (m5d-running-hardware-has-the-source-coordinate s14-reached-short-sites-decode-to-noniterative-operations)
    :in-theory (union-theories '(s14-progress-domain m5d-clock-signals-p unsigned-byte-p
       integer-range-p natp nth (:e zp) (:e expt) (:e equal) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local (defthmd s14-reached-short-aligned-cursor-words
  (implies (equal cursor (list 1 0 pc age i j k ell pos limit))
    (and (equal (nth 2 cursor) pc) (equal (nth 3 cursor) age) (equal (nth 8 cursor) pos)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s14-reached-short-age-source-is-the-cursor-term
  (equal (s14-arithmetic-source-word "age") (nth 3 (m5d-vg-prior-terms *m5d-vg-cursor-fields*)))
  :hints (("Goal" :in-theory (union-theories '((:e s14-arithmetic-source-word)
      (:e nth) (:e m5d-vg-prior-terms) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s14-reached-short-evaluate-fitted-bitand
  (equal (svex-eval (svex-call 'bitand (list a b)) env)
         (4vec-bitand (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-reached-short-false-bit-clears-the-fitted-and
  (and (equal (4vec-bitand 0 value) 0) (equal (4vec-bitand value 0) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand)))))

(local (defthmd s14-reached-short-fitted-case-test-evaluates-to-a-bit
  (equal (svex-eval (m5d-vg-test '=== a b) env)
         (if (equal (svex-eval a env) (svex-eval b env)) 1 0))
  :hints (("Goal" :in-theory (enable m5d-vg-test s14-public-limit-term svex-eval svexlist-eval svex-apply
                                     4vec-=== 4vec-equiv 4vec-concat bool->vec)))))

(defund s14-reached-short-exp-return-p (prior rx)
  (let* ((env (s14-public-native-base 1 rx prior))
         (endpoint (svex-eval (m5d-vg-status-bit "endpoint_select_q") env))
         (low (m5d-vg-pack (m5d-vg-exp-contacts 31))))
    (and (equal (svex-eval (m5d-vg-status-bit "exp_valid") env) 1)
         (equal (svex-eval (m5d-vg-status-bit "exp_range") env) 0)
         (or (equal endpoint 1)
             (and (equal endpoint 0)
                  (equal (svex-eval (m5d-vg-test '< 0 low) env) 1)
                  (equal (svex-eval (m5d-vg-test '< low 1073741825) env) 1))))))

(local (defthmd s14-reached-short-evaluate-fitted-conditional
  (equal (svex-eval (svex-call '? (list test a b)) env)
         (4vec-? (svex-eval test env) (svex-eval a env) (svex-eval b env)))
  :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply)))))

(local (defthmd s14-reached-short-fitted-conditional-uses-its-binary-selector
  (and (equal (4vec-? 0 (svex-eval x env) (svex-eval y env)) (svex-eval y env))
       (equal (4vec-? 1 (svex-eval x env) (svex-eval y env)) (svex-eval x env))
       (equal (4vec-? 0 x 1) 1)
       (equal (4vec-? 1 (svex-eval x env) 1) (svex-eval x env))
       (equal (4vec-? 1 1 x) 1))
  :hints (("Goal" :in-theory (enable 4vec-? 3vec-?)))))

(local (defthmd s14-reached-short-fitted-implication-uses-its-binary-selector
  (equal (svex-eval (m5d-vg-imp a b) env)
         (4vec-? (svex-eval a env) (svex-eval b env) 1))
  :hints (("Goal"
    :in-theory (union-theories '(m5d-vg-imp s14-reached-short-evaluate-fitted-conditional
       s14-reached-arithmetic-eval-integer (:e integerp) (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s14-reached-short-cursor-health-follows-from-the-selected-exp-return
  (let ((op (car (s14-progress-decode pc pos))))
    (implies (and (equal (m5d-vg-cursor-view prior) (list 1 0 pc age i j k ell pos limit))
                  (natp age) (< age 8) (not (member-equal op '(9 11)))
                  (implies (and (equal age 2) (equal op 2))
                    (s14-reached-short-exp-return-p prior rx)))
      (m5d-vg-healthy-contacts prior rx)))
  :hints (("Goal" :cases ((equal age 2) (equal (car (s14-progress-decode pc pos)) 2))
    :use (s14-reached-cursor-operation-code-is-the-real-decode
          (:instance s14-reached-short-aligned-cursor-words (cursor (m5d-vg-cursor-view prior)))
          (:instance s14-reached-arithmetic-controls-read-the-prior-cursor-and-real-pins (rst 1)))
    :in-theory (union-theories '(m5d-vg-healthy-contacts m5d-vg-arithmetic-healthy m5d-vg-all
        s14-reached-short-age-source-is-the-cursor-term (:e m5d-vg-prior-terms)
        s14-reached-short-fitted-case-test-evaluates-to-a-bit s14-reached-arithmetic-eval-integer
        s14-reached-short-false-bit-clears-the-fitted-and s14-reached-short-evaluate-fitted-bitand
        s14-reached-short-exp-return-p s14-reached-short-evaluate-fitted-conditional
        s14-reached-short-fitted-implication-uses-its-binary-selector
        s14-reached-short-fitted-conditional-uses-its-binary-selector (:e 4vec-?) (:e 4vec-bitand)
        member-equal (:e nth) (:e natp) (:e integerp) (:e bitp) (:e equal) (:e not) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defund s14-reached-short-cursor-state-p (pc age i j k ell pos limit prior)
  (let ((view (list 1 0 pc age i j k ell pos limit)))
    (and (equal (m5d-vg-cursor-view prior) view) (s14-progress-domain view))))

(local (defthmd s14-reached-short-nonissue-edge-is-live-and-advances
  (implies (and (member-equal pc *s14-reached-short-sites*) (natp age) (not (equal age 2)) (< age 7)
                (s14-reached-short-cursor-state-p pc age i j k ell pos limit prior)
                (s14-reached-arithmetic-interval-p prior (list rx)))
    (and (equal (svex-eval (s14-arithmetic-live-at pc age) (s14-public-native-base 1 rx prior)) 1)
         (s14-reached-short-cursor-state-p pc (1+ age) i j k ell pos limit
                                           (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use (s14-reached-short-site-has-an-eight-clock-original-slot
          s14-reached-short-cursor-health-follows-from-the-selected-exp-return
          s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age
          s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock)
    :in-theory (union-theories '(s14-reached-arithmetic-interval-p s14-reached-short-cursor-state-p
       natp (:e endp) (:e binary-+) (:e equal) (:e <) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defun s14-reached-short-window-induction (age prior samples)
  (declare (xargs :measure (acl2-count samples)))
  (if (endp samples) (list age prior)
    (s14-reached-short-window-induction (1+ age)
       (s14-public-native-high prior 1 (car samples)) (cdr samples)))))

(defthmd s14-reached-short-slots-derive-the-native-interior-window
  (let ((end (+ age (len samples))))
    (implies (and (member-equal pc *s14-reached-short-sites*)
                  (natp age) (<= 3 age) (<= end 7)
                  (s14-reached-short-cursor-state-p pc age i j k ell pos limit prior)
                  (s14-reached-arithmetic-interval-p prior samples))
      (and (s14-native-arithmetic-window-p pc age prior samples)
           (s14-reached-short-cursor-state-p pc end i j k ell pos limit
                                             (s14-native-arithmetic-history prior samples)))))
  :hints (("Goal" :induct (s14-reached-short-window-induction age prior samples)
    :in-theory (e/d (s14-native-arithmetic-window-p s14-native-arithmetic-history
                     s14-reached-arithmetic-interval-p)
                    (s14-reached-short-cursor-state-p m5d-vg-uncancelled m5d-vg-known-words
                     s14-arithmetic-live-at svex-eval s14-public-native-high
                     s14-public-native-base member-equal acl2::member-of-cons)))
   ("Subgoal *1/2"
    :use ((:instance s14-reached-short-nonissue-edge-is-live-and-advances (rx (car samples)))))))

(defthmd s14-reached-short-source-tests-qualify-the-age-two-data-guard
  (implies (and (equal (svex-eval (s14-arithmetic-live-at pc 2) env) 1)
                (s14-reached-arithmetic-tests-pass-p
                  (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env))
    (equal (svex-eval (s14-fast-live-data-guard pc) env) 1))
  :hints (("Goal"
    :in-theory (union-theories '(s14-fast-live-data-guard s14-reached-arithmetic-tests-pass-p
       s14-reached-arithmetic-successful-tests-enable-the-guard car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-reached-short-slot-derives-issue-interior-and-retire-controls
  (let* ((after-issue (s14-public-native-high prior 1 issue-rx))
         (retire (s14-native-arithmetic-history after-issue holds))
         (env (s14-public-native-base 1 issue-rx prior)))
    (implies (and (member-equal pc *s14-reached-short-sites*)
                  (s14-reached-short-cursor-state-p pc 2 i j k ell pos limit prior)
                  (implies (equal (car (s14-progress-decode pc pos)) 2)
                    (s14-reached-short-exp-return-p prior issue-rx))
                  (equal (len holds) 4)
                  (s14-reached-arithmetic-interval-p prior
                    (cons issue-rx (append holds (list retire-rx)))))
      (and (bitp issue-rx) (bitp retire-rx)
           (equal (svex-eval (s14-arithmetic-live-at pc 2) env) 1)
           (s14-native-arithmetic-window-p pc 3 after-issue holds)
           (equal (svex-eval (s14-arithmetic-live-at pc 7)
                             (s14-public-native-base 1 retire-rx retire)) 1)
           (equal (s14-scratch-base-register-word (s14-scratch-selected-pc-field) retire) pc))))
  :hints (("Goal"
    :use ((:instance s14-reached-short-site-has-an-eight-clock-original-slot (age 2))
          (:instance s14-reached-short-cursor-health-follows-from-the-selected-exp-return (age 2) (rx issue-rx))
          (:instance s14-reached-arithmetic-one-real-clock-advances-the-live-slot-age (age 2) (rx issue-rx))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock (age 2) (rx issue-rx))
          (:instance s14-reached-arithmetic-interval-splits-at-any-prefix (prefix holds)
                     (suffix (list retire-rx)) (prior (s14-public-native-high prior 1 issue-rx)))
          (:instance s14-reached-short-slots-derive-the-native-interior-window
                     (prior (s14-public-native-high prior 1 issue-rx)) (age 3) (samples holds))
          (:instance s14-reached-cursor-and-real-permit-qualify-the-arithmetic-clock
                     (age 7) (rx retire-rx)
                     (prior (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) holds)))
          (:instance s14-selected-result-pc-is-the-prior-cursor-pc
                     (prior (s14-native-arithmetic-history (s14-public-native-high prior 1 issue-rx) holds))))
    :in-theory (union-theories '(s14-reached-short-cursor-state-p s14-reached-arithmetic-interval-p
       nth (:e zp) (:e endp) (:e natp) (:e <) (:e equal) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-short-sites-contain-the-fast-and-product-classes
  (implies (or (member-equal pc *s14-fast-certified-sites*)
               (member-equal pc *s14-native-product-clock-sites*))
    (member-equal pc *s14-reached-short-sites*))
  :hints (("Goal"
    :use ((:instance acl2::member-of-append (acl2::a pc)
            (acl2::x *s14-fast-certified-sites*) (acl2::y *s14-native-product-clock-sites*)))
    :in-theory (union-theories '((:e append)) (theory 'minimal-theory))
    :do-not-induct t)))

(defthmd s14-reached-50-fast-slots-deliver-the-original-transaction-at-age-seven
  (let* ((env (s14-public-native-base 1 issue-rx prior))
         (payload (s14-fast-age-two-payload env))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (after-issue (s14-public-native-high prior 1 issue-rx))
         (retire (s14-native-arithmetic-history after-issue holds))
         (snapshot (mv-nth 1 (s14-native-half-clock retire 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (s14-reached-short-cursor-state-p pc 2 i j k ell pos limit prior)
                  (implies (equal (car (s14-progress-decode pc pos)) 2)
                    (s14-reached-short-exp-return-p prior issue-rx))
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc '(29 37 38 39))
                    (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx prior))
                  (s14-physical-issue-source-domain pc payload)
                  (equal (s14-simple-physical-words pc payload)
                         (s14-simple-m1-transaction-reads decoded ram rom tape))
                  (equal (len holds) 4)
                  (s14-reached-arithmetic-interval-p prior
                    (cons issue-rx (append holds (list retire-rx)))))
      (let ((word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-native-fast-Q retire) word)
             (equal (s14-native-store-result-projection 64 snapshot) word)))))
  :hints (("Goal"
    :use (s14-reached-short-sites-contain-the-fast-and-product-classes
          s14-reached-short-slot-derives-issue-interior-and-retire-controls
          (:instance s14-reached-short-source-tests-qualify-the-age-two-data-guard
                     (env (s14-public-native-base 1 issue-rx prior)))
          (:instance s14-all-50-fast-sites-write-the-original-word-on-the-real-age-seven-clock
                     (issue-prior prior) (hold-rx holds)))
    :in-theory (union-theories '((:e equal)) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-short-slot-entry-advances-two-real-clocks-to-issue
  (let* ((after-zero (s14-public-native-high entry 1 r0))
         (issue-prior (s14-public-native-high after-zero 1 r1)))
    (implies (and (member-equal pc *s14-reached-short-sites*)
                  (s14-reached-short-cursor-state-p pc 0 i j k ell pos limit entry)
                  (s14-reached-arithmetic-interval-p entry (list* r0 r1 samples)))
      (and (s14-reached-short-cursor-state-p pc 2 i j k ell pos limit issue-prior)
           (s14-reached-arithmetic-interval-p issue-prior samples))))
  :hints (("Goal"
    :use ((:instance s14-reached-short-nonissue-edge-is-live-and-advances
                     (age 0) (prior entry) (rx r0))
          (:instance s14-reached-short-nonissue-edge-is-live-and-advances
                     (age 1) (prior (s14-public-native-high entry 1 r0)) (rx r1)))
    :in-theory (union-theories '(s14-reached-arithmetic-interval-p (:e natp) (:e endp)
        (:e binary-+) (:e equal) (:e <) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-50-fast-slots-deliver-the-original-transaction-from-age-zero
  (let* ((prior (s14-public-native-high (s14-public-native-high entry 1 r0) 1 r1))
         (env (s14-public-native-base 1 issue-rx prior))
         (payload (s14-fast-age-two-payload env))
         (decoded (list (nth pc *s14-pc-insns*) locals))
         (after-issue (s14-public-native-high prior 1 issue-rx))
         (retire (s14-native-arithmetic-history after-issue holds))
         (snapshot (mv-nth 1 (s14-native-half-clock retire 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-fast-certified-sites*)
                  (s14-reached-short-cursor-state-p pc 0 i j k ell pos limit entry)
                  (implies (equal (car (s14-progress-decode pc pos)) 2)
                    (s14-reached-short-exp-return-p prior issue-rx))
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc '(29 37 38 39))
                    (s14-rotary-even-issue-supplies-retained-b-p pc even-prior even-edges even-rx prior))
                  (s14-physical-issue-source-domain pc payload)
                  (equal (s14-simple-physical-words pc payload)
                         (s14-simple-m1-transaction-reads decoded ram rom tape))
                  (equal (len holds) 4)
                  (s14-reached-arithmetic-interval-p entry
                    (list* r0 r1 issue-rx (append holds (list retire-rx)))))
      (let ((word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-native-fast-Q retire) word)
             (equal (s14-native-store-result-projection 64 snapshot) word)))))
  :hints (("Goal"
    :use (s14-reached-short-sites-contain-the-fast-and-product-classes
          (:instance s14-reached-short-slot-entry-advances-two-real-clocks-to-issue
                     (samples (cons issue-rx (append holds (list retire-rx)))))
          (:instance s14-reached-50-fast-slots-deliver-the-original-transaction-at-age-seven
                     (prior (s14-public-native-high (s14-public-native-high entry 1 r0) 1 r1))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
