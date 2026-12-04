(in-package "SV")

(include-book "native-intake-writeback-slots" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-original-decode-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)

(local
 (defthmd s14-intake-site-in-original-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-original-arithmetic-site-list n)))
   :hints (("Goal" :induct (s14-original-arithmetic-site-list n)
     :in-theory (enable s14-original-arithmetic-site-list member-equal natp)))))

(defthmd s14-intake-writeback-covers-all-104-original-sites
  (implies (and (natp pc) (< pc 104))
    (or (member-equal pc *s14-fast-certified-sites*)
        (member-equal pc *s14-native-product-clock-sites*)
        (member-equal pc *s14-root-sites*)
        (member-equal pc *s14-div-sites*)))
  :hints (("Goal"
    :use (s14-native-writeback-proofs-partition-all-104-original-sites
          (:instance s14-intake-site-in-original-range (n 104))
          (:instance acl2::subsetp-member
            (acl2::a pc) (acl2::x (s14-original-arithmetic-site-list 104))
            (acl2::y (append *s14-fast-certified-sites* *s14-native-product-clock-sites*
                             *s14-root-sites* *s14-div-sites*)))
          (:instance acl2::member-of-append (acl2::a pc) (acl2::x *s14-fast-certified-sites*)
            (acl2::y (append *s14-native-product-clock-sites* *s14-root-sites* *s14-div-sites*)))
          (:instance acl2::member-of-append (acl2::a pc) (acl2::x *s14-native-product-clock-sites*)
            (acl2::y (append *s14-root-sites* *s14-div-sites*)))
          (:instance acl2::member-of-append (acl2::a pc) (acl2::x *s14-root-sites*)
            (acl2::y *s14-div-sites*)))
    :in-theory (union-theories '((:e natp) (:e binary-append))
                               (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

; The slot prefix supplies the original reads. The remaining inputs describe
; the actual clock window and the selected engine's local numerical domain.
(defund s14-intake-retirement-inputs-p
    (entry r0 r1 r2 ticks holds rx pc i j k ell pos limit ram rom tape
           even-prior even-edges even-rx)
  (b* ((issue (s14-intake-age-two-state entry r0 r1))
       (env (s14-public-native-base 1 r2 issue))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
    (and (s14-intake-transaction-prefix-p entry r0 r1 r2 pc i j k ell pos limit ram rom tape)
         (s14-reached-arithmetic-interval-p issue
           (cons r2 (append ticks (append holds (list rx)))))
         (cond ((member-equal pc *s14-fast-certified-sites*)
                (and (equal ticks nil) (equal (len holds) 4)
                     (implies (equal (car (s14-progress-decode pc pos)) 2)
                       (s14-reached-short-exp-return-p issue r2))
                     (s14-reached-arithmetic-tests-pass-p
                       (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                     (implies (member-equal pc '(29 37 38 39))
                       (s14-rotary-even-issue-supplies-retained-b-p
                        pc even-prior even-edges even-rx issue))
                     (s14-physical-issue-source-domain pc (s14-fast-age-two-payload env))))
               ((member-equal pc *s14-native-product-clock-sites*)
                (and (equal ticks nil)
                     (equal holds (list (nth 0 holds) (nth 1 holds) (nth 2 holds) (nth 3 holds)))
                     (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)
                     (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc)
                       (s14-m1-multiply-source-words decoded ram rom tape))))
               ((member-equal pc (append *s14-root-sites* *s14-div-sites*))
                (b* ((rootp (s14-iterative-root-site-p pc))
                     (args (acl2::tp-args (cddar decoded) (cadr decoded) ram rom tape)))
                  (and (s14-reached-iterative-idle-p rootp issue)
                       (equal (svex-eval (s14-intake-iterative-live-data-guard pc) env) 1)
                       (if rootp (unsigned-byte-p 45 (cadar args))
                         (and (signed-byte-p 64 (cadar args))
                              (unsigned-byte-p 64 (cadadr args)) (posp (cadadr args))))
                       (equal (len ticks) (if rootp 23 64))
                       (equal (len holds) (if rootp 101 60)))))
               (t nil)))))

(defthmd s14-intake-slot-prefix-supplies-its-original-64-bit-retirement-word
  (b* ((prior (s14-intake-writeback-prior entry r0 r1 r2 ticks holds))
       (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
    (implies (s14-intake-retirement-inputs-p entry r0 r1 r2 ticks holds rx
                  pc i j k ell pos limit ram rom tape even-prior even-edges even-rx)
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
             (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
  :hints (("Goal"
    :use ((:instance s14-intake-fast-writeback-is-the-original-word-on-the-real-age-seven-clock
                     (retire-rx rx))
          (:instance s14-intake-product-writeback-is-the-original-word-on-the-real-age-seven-clock
                     (r3 (nth 0 holds)) (r4 (nth 1 holds)) (r5 (nth 2 holds)) (r6 (nth 3 holds))
                     (retire-rx rx))
          (:instance s14-intake-iterative-writeback-is-the-original-word-on-the-real-age-127-clock
                     (retire-rx rx)))
    :in-theory (union-theories '(s14-intake-retirement-inputs-p binary-append
               (:e binary-append) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-intake-normalized-counter-lookup-agrees
   (implies (and (s14-scratch-legal-counter x)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (nfix (acl2::tp-get x a)) (nfix (acl2::tp-get x b))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-legal-counter s14-scratch-two-counter-envs-match
                                 member-equal (:e equal) (:e endp) car-cons cdr-cons)
                               (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-intake-tp-index-only-uses-normalized-counters
   (implies (and (s14-scratch-index-uses-real-counters x)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-index x a) (acl2::tp-index x b)))
   :hints (("Goal"
      :use (s14-intake-normalized-counter-lookup-agrees
            (:instance s14-intake-normalized-counter-lookup-agrees (x (cadr x)))
            (:instance s14-intake-normalized-counter-lookup-agrees (x (caddr x))))
      :in-theory (e/d (s14-scratch-index-uses-real-counters acl2::tp-index)
         (s14-scratch-two-counter-envs-match s14-scratch-legal-counter acl2::tp-get nfix))
      :do-not-induct t))))

(local
 (defthmd s14-intake-tp-indices-only-use-normalized-counters
   (implies (and (s14-scratch-indices-use-real-counters xs)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-indices xs a) (acl2::tp-indices xs b)))
   :hints (("Goal" :induct (len xs)
     :in-theory (union-theories '(acl2::tp-indices s14-scratch-indices-use-real-counters
                s14-intake-tp-index-only-uses-normalized-counters
                (:induction len) atom car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-intake-tp-address-only-uses-normalized-counters
   (implies (and (s14-scratch-address-uses-real-counters addr)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-address addr a) (acl2::tp-address addr b)))
   :hints (("Goal" :in-theory (union-theories '(s14-scratch-address-uses-real-counters
                     acl2::tp-address s14-intake-tp-indices-only-use-normalized-counters)
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-intake-args-use-original-counters-p (args)
   (if (endp args) t
     (and (if (consp (car args))
              (s14-scratch-address-uses-real-counters (car args))
            (s14-scratch-index-uses-real-counters (car args)))
          (s14-intake-args-use-original-counters-p (cdr args))))))

(local
 (defthmd s14-intake-tp-args-only-use-normalized-counters
   (implies (and (s14-intake-args-use-original-counters-p args)
                 (s14-scratch-two-counter-envs-match a b))
     (equal (acl2::tp-args args a ram rom tape) (acl2::tp-args args b ram rom tape)))
   :hints (("Goal" :induct (len args)
     :in-theory (union-theories '(acl2::tp-args s14-intake-args-use-original-counters-p
                     s14-intake-tp-address-only-uses-normalized-counters
                     s14-intake-tp-index-only-uses-normalized-counters (:induction len)
                     atom endp car-cons cdr-cons)
       (theory 'minimal-theory))))))

(local
 (defun s14-intake-catalog-uses-original-counters-p (code)
   (if (endp code) t
     (and (s14-scratch-address-uses-real-counters (cadar code))
          (s14-intake-args-use-original-counters-p (cddar code))
          (s14-intake-catalog-uses-original-counters-p (cdr code))))))

(local (assert-event (s14-intake-catalog-uses-original-counters-p *s14-pc-insns*)))

(local
 (defthmd s14-intake-indexed-instruction-uses-original-counters
   (implies (and (natp pc) (< pc (len code)) (s14-intake-catalog-uses-original-counters-p code))
     (and (s14-scratch-address-uses-real-counters (cadr (nth pc code)))
          (s14-intake-args-use-original-counters-p (cddr (nth pc code)))))
   :hints (("Goal" :induct (nth pc code)
     :in-theory (e/d (s14-intake-catalog-uses-original-counters-p nth)
                     (s14-scratch-address-uses-real-counters s14-intake-args-use-original-counters-p))))))

(defthmd s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
  (let ((template (s14-selected-entry-decoded-op pc i j k ell pos)))
    (implies (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
      (equal (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape)
             (acl2::tp-transaction template ram rom tape))))
  :hints (("Goal"
    :use (s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
          (:instance s14-intake-indexed-instruction-uses-original-counters (code *s14-pc-insns*))
          (:instance s14-intake-tp-address-only-uses-normalized-counters
            (addr (cadr (nth pc *s14-pc-insns*))) (a (s14-entry-locals i j k ell pos))
            (b (cadr (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                                      (acl2::m5d-pc-index pc ell pos i j k)))))
          (:instance s14-intake-tp-args-only-use-normalized-counters
            (args (cddr (nth pc *s14-pc-insns*))) (a (s14-entry-locals i j k ell pos))
            (b (cadr (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                                      (acl2::m5d-pc-index pc ell pos i j k))))))
    :in-theory (union-theories '(acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
                  acl2::m5d-cursor-transaction acl2::tp-transaction s14-selected-entry-decoded-op
                  s14-entry-locals s14-scratch-logical-counter-inputs
                  (:e s14-intake-catalog-uses-original-counters-p) (:e len) (:e nth)
                  (:e zp) (:e binary-+) (:e equal) nth car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-intake-slot-prefix-retires-the-literal-original-cursor-result
  (let ((prior (s14-intake-writeback-prior entry r0 r1 r2 ticks holds)))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (s14-intake-retirement-inputs-p entry r0 r1 r2 ticks holds rx
                    pc i j k ell pos limit ram rom tape even-prior even-edges even-rx))
      (equal (s14-native-store-result-projection 64 (s14-public-native-pre prior 1 rx))
             (loghead 64 (nth 3 (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))))))
  :hints (("Goal"
    :use (s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
          s14-intake-slot-prefix-supplies-its-original-64-bit-retirement-word)
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
