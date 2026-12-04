(in-package "SV")
(include-book "native-reached-short-windows" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local (defthmd s14-reached-product-eval-bitand
  (equal (svex-eval (svex-call 'bitand (list left right)) env)
         (4vec-bitand (svex-eval left env) (svex-eval right env)))
  :hints (("Goal" :in-theory (e/d (svex-eval svexlist-eval svex-apply) (4vec-bitand))))))

(local (defthmd s14-reached-product-conjoin-a-final-known-bit
  (implies (equal (svex-eval bit env) 1)
    (equal (svex-eval (s14-arithmetic-and (append terms (list bit))) env)
           (svex-eval (s14-arithmetic-and terms) env)))
  :hints (("Goal" :induct (len terms)
    :in-theory (union-theories '((:induction len) s14-arithmetic-and binary-append endp
        s14-reached-product-eval-bitand svex-eval-of-quoted car-cons cdr-cons
        (:e svex-kind) (:e svex-quote->val) (:e 4vec-bitand)) (theory 'minimal-theory))))))

(local (defthmd s14-reached-product-selected-operand-guard-tail-is-already-a-list
  (equal (true-list-fix (s14-fast-ready-terms roles)) (s14-fast-ready-terms roles))
  :hints (("Goal" :induct (s14-fast-ready-terms roles)
    :in-theory (enable true-list-fix s14-fast-ready-terms)))))

(local (defthmd s14-reached-product-issue-guard-follows-from-selected-inputs-and-B-fetch-history
  (let ((env (s14-public-native-base 1 issue-rx prior)))
    (implies (and (equal (svex-eval (s14-fast-live-data-guard pc) env) 1)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                         (equal prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx)))))
      (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1)))
  :hints (("Goal" :cases ((member-equal pc *s14-product-sites-using-retained-b*))
    :use (s14-B-cold-and-selected-storage-fetches-establish-the-retained-word
          (:instance s14-reached-product-conjoin-a-final-known-bit
            (terms (cons (s14-arithmetic-live-at pc 2)
                         (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*)))))
            (bit (s14-arithmetic-known-word (s14-arithmetic-source-word "b")))
            (env (s14-public-native-base 1 issue-rx prior))))
    :in-theory (union-theories '(s14-native-product-phase-guard s14-fast-live-data-guard
      s14-arithmetic-eval-known-word s14-reached-product-selected-operand-guard-tail-is-already-a-list acl2::append-of-nil
      binary-append car-cons cdr-cons (:e equal)) (theory 'minimal-theory))
    :do-not-induct t))))

(defun s14-reached-product-stage-fields (pc age)
  (case age
    (3 (cons *s14-native-product-accumulator*
             (s14-native-product-dsp-inputs (s14-routed-product-kind pc))))
    (4 (list *s14-native-product-accumulator* *s14-native-product-registered*))
    (otherwise (list *s14-native-product-mac*))))

(defun s14-reached-product-binary-register-fields-p (fields prior)
  (if (endp fields) t
    (and (integerp (s14-scratch-base-register-word (car fields) prior))
         (s14-reached-product-binary-register-fields-p (cdr fields) prior))))

(local (defun s14-reached-product-fields-use-delay-registers-p (fields)
  (if (endp fields) t
    (let ((key (s14-public-register-key (cadar fields))))
      (and (natp (caddar fields)) (not (equal (svar-fix key) "service_rst_n"))
           (not (equal (svar-fix key) "uart_rx_d"))
           (not (svex-env-boundp key (cadddr (s14-machine-tables))))
           (s14-reached-product-fields-use-delay-registers-p (cdr fields)))))))

(local (defthmd s14-reached-product-stage-fields-are-physical-delay-registers
  (s14-reached-product-fields-use-delay-registers-p (s14-reached-product-stage-fields pc age))
  :hints (("Goal" :cases ((equal age 3) (equal age 4) (eq (s14-routed-product-kind pc) :weight))
    :in-theory (union-theories '(s14-reached-product-stage-fields s14-native-product-dsp-inputs
       (:e s14-reached-product-fields-use-delay-registers-p) (:e cons) (:e append) (:e equal))
       (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-product-delayed-field-eval-is-the-register-word
  (implies (s14-reached-product-fields-use-delay-registers-p (list field))
    (equal (svex-eval (s14-public-previous-term field) (s14-public-native-base 1 rx prior))
           (s14-scratch-base-register-word field prior)))
  :hints (("Goal" :use ((:instance s14-arithmetic-evaluated-delayed-word-is-the-prior-field (rst 1)))
    :in-theory (union-theories '(s14-scratch-base-register-word s14-reached-product-fields-use-delay-registers-p
        (:e endp) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-product-binary-register-fields-pass-the-known-tests
  (implies (and (s14-reached-product-binary-register-fields-p fields prior)
                (s14-reached-product-fields-use-delay-registers-p fields))
    (s14-reached-arithmetic-tests-pass-p
      (s14-arithmetic-prior-known-terms fields) (s14-public-native-base 1 rx prior)))
  :hints (("Goal" :induct (len fields)
    :in-theory (union-theories '((:induction len) s14-reached-product-binary-register-fields-p
       s14-reached-product-fields-use-delay-registers-p s14-reached-product-delayed-field-eval-is-the-register-word
       s14-arithmetic-eval-known-word s14-reached-arithmetic-tests-pass-p s14-arithmetic-prior-known-terms
       endp (:e endp) car-cons cdr-cons) (theory 'minimal-theory))))))

(local (defthmd s14-reached-product-stage-clock-uses-the-derived-binary-words
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (member-equal age '(3 4 5 6))
                  (equal (svex-eval (s14-arithmetic-live-at pc age) env) 1)
                  (s14-reached-product-binary-register-fields-p (s14-reached-product-stage-fields pc age) prior))
      (equal (svex-eval (s14-native-product-phase-guard pc age) env) 1)))
  :hints (("Goal" :cases ((equal age 3) (equal age 4) (equal age 5))
    :use (s14-reached-product-stage-fields-are-physical-delay-registers
          (:instance s14-reached-product-binary-register-fields-pass-the-known-tests
                     (fields (s14-reached-product-stage-fields pc age))))
    :in-theory (union-theories '(s14-native-product-phase-guard s14-reached-product-stage-fields
        s14-reached-arithmetic-tests-pass-p s14-reached-arithmetic-successful-tests-enable-the-guard
        member-equal (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not-induct t))))

(local (defthmd s14-reached-product-pc-selects-the-original-lane
  (implies (member-equal pc *s14-native-product-clock-sites*)
    (and (natp pc) (< pc 104) (s14-routed-product-kind pc)))
  :hints (("Goal" :in-theory (e/d (s14-routed-product-kind) (nth)) :do-not-induct t))))

(local (defthmd s14-reached-product-issue-establishes-binary-dsp-and-seed
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (equal (svex-eval (s14-native-product-phase-guard pc 2) env) 1))
      (s14-reached-product-binary-register-fields-p
        (s14-reached-product-stage-fields pc 3) (s14-public-native-high prior 1 rx))))
  :hints (("Goal" :cases ((eq (s14-routed-product-kind pc) :weight)
                            (eq (s14-routed-product-kind pc) :mul))
    :use (s14-native-product-issue-captures-the-routed-seed-and-signed-lanes)
    :in-theory (union-theories '(s14-native-product-issued-view s14-native-product-dsp-pair
       s14-issued-product-registers-spec s14-reached-product-stage-fields s14-native-product-dsp-inputs
       s14-reached-product-binary-register-fields-p (:type-prescription acl2::loghead-type)
       nth (:e endp) (:e zp) (:e append) (:e equal) (:e integerp) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-product-dsp-edge-establishes-binary-product-and-seed
  (let ((env (s14-public-native-base 1 rx prior)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (equal (svex-eval (s14-native-product-phase-guard pc 3) env) 1))
      (s14-reached-product-binary-register-fields-p
        (s14-reached-product-stage-fields pc 4) (s14-public-native-high prior 1 rx))))
  :hints (("Goal"
    :use (s14-reached-product-pc-selects-the-original-lane s14-native-product-at-age-three-is-the-routed-dsp-product
          (:instance s14-aged-three-native-product-register-takes-the-literal-dsp-outputs
                     (issued (s14-native-product-issued-view pc prior)) (previous-product 0) (other-issue-data nil)))
    :in-theory (union-theories '(s14-mapped-product-word s14-reached-product-stage-fields
       s14-reached-product-binary-register-fields-p (:type-prescription acl2::loghead-type)
       (:e endp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-product-mac-edge-establishes-the-binary-write-word
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp rx)
                  (member-equal age '(4 5))
                  (equal (svex-eval (s14-native-product-phase-guard pc age) env) 1))
      (s14-reached-product-binary-register-fields-p (s14-reached-product-stage-fields pc (1+ age)) next)))
  :hints (("Goal" :cases ((equal age 4))
    :use (s14-reached-product-pc-selects-the-original-lane
          s14-native-product-mac-adds-or-subtracts-at-four-and-holds-through-six
          (:instance s14-aged-four-mac-register-adds-or-subtracts-and-later-clocks-hold
                     (acc (s14-scratch-base-register-word *s14-native-product-accumulator* prior))
                     (product (s14-scratch-base-register-word *s14-native-product-registered* prior))
                     (previous (s14-scratch-base-register-word *s14-native-product-mac* prior))
                     (other-low 0) (other-high 0) (other-trained 0)))
    :in-theory (union-theories '(s14-reached-product-stage-fields
       s14-reached-product-binary-register-fields-p (:type-prescription acl2::loghead-type)
       member-equal (:e unsigned-byte-p) (:e binary-+) (:e endp) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local (defthmd s14-reached-product-following-phase-guard-from-previous-clock-and-live-cursor
  (let* ((env (s14-public-native-base 1 rx prior))
         (next (s14-public-native-high prior 1 rx))
         (next-env (s14-public-native-base 1 next-rx next)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (bitp rx) (member-equal age '(2 3 4 5))
                  (equal (svex-eval (s14-native-product-phase-guard pc age) env) 1)
                  (equal (svex-eval (s14-arithmetic-live-at pc (1+ age)) next-env) 1))
      (equal (svex-eval (s14-native-product-phase-guard pc (1+ age)) next-env) 1)))
  :hints (("Goal" :cases ((equal age 2) (equal age 3) (equal age 4))
    :use (s14-reached-product-issue-establishes-binary-dsp-and-seed
          s14-reached-product-dsp-edge-establishes-binary-product-and-seed
          s14-reached-product-mac-edge-establishes-the-binary-write-word
          (:instance s14-reached-product-stage-clock-uses-the-derived-binary-words
                     (age (1+ age)) (prior (s14-public-native-high prior 1 rx)) (rx next-rx)))
    :in-theory (union-theories '(member-equal (:e equal) (:e binary-+) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-product-window-follows-from-selected-issue-and-native-cursor-history
  (let ((after-issue (s14-public-native-high prior 1 r2)))
    (implies (and (member-equal pc *s14-native-product-clock-sites*) (bitp r2)
                  (equal (svex-eval (s14-native-product-phase-guard pc 2)
                                    (s14-public-native-base 1 r2 prior)) 1)
                  (s14-native-arithmetic-window-p pc 3 after-issue (list r3 r4 r5 r6)))
      (s14-native-product-window-p pc 3 after-issue (list r3 r4 r5 r6))))
  :hints (("Goal"
    :use ((:instance s14-reached-product-following-phase-guard-from-previous-clock-and-live-cursor
                     (age 2) (rx r2) (next-rx r3))
          (:instance s14-reached-product-following-phase-guard-from-previous-clock-and-live-cursor
                     (age 3) (prior (s14-public-native-high prior 1 r2)) (rx r3) (next-rx r4))
          (:instance s14-reached-product-following-phase-guard-from-previous-clock-and-live-cursor
                     (age 4) (prior (s14-public-native-high (s14-public-native-high prior 1 r2) 1 r3))
                     (rx r4) (next-rx r5))
          (:instance s14-reached-product-following-phase-guard-from-previous-clock-and-live-cursor
                     (age 5) (prior (s14-public-native-high
                                      (s14-public-native-high (s14-public-native-high prior 1 r2) 1 r3)
                                      1 r4))
                     (rx r5) (next-rx r6)))
    :in-theory (union-theories '(s14-native-arithmetic-window-p s14-native-product-window-p
       (:e member-equal) (:e binary-+) (:e endp) (:e equal) car-cons cdr-cons) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-34-product-slots-deliver-the-original-transaction-at-age-seven
  (let* ((env (s14-public-native-base 1 r2 prior))
         (rx-bits (list r2 r3 r4 r5 r6))
         (payload (s14-native-product-issue-payload prior rx-bits))
         (retire (s14-native-arithmetic-history prior rx-bits))
         (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
         (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (rom (acl2::stories260k-fixed-rom))
         (snapshot (mv-nth 1 (s14-native-half-clock retire 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (s14-reached-short-cursor-state-p pc 2 i j k ell pos limit prior)
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                         (equal prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx))))
                  (equal (s14-genuine-multiply-operands pc payload)
                         (s14-m1-multiply-source-words decoded ram rom tape))
                  (s14-reached-arithmetic-interval-p prior (list r2 r3 r4 r5 r6 retire-rx)))
      (let ((word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-scratch-base-register-word *s14-native-product-mac* retire) word)
             (equal (s14-native-store-result-projection 64 snapshot) word)))))
  :hints (("Goal"
    :use (s14-reached-short-sites-contain-the-fast-and-product-classes
          (:instance s14-reached-product-site-does-not-issue-an-exp-request (age 2))
          (:instance s14-reached-short-slot-derives-issue-interior-and-retire-controls
                     (issue-rx r2) (holds (list r3 r4 r5 r6)))
          (:instance s14-reached-short-source-tests-qualify-the-age-two-data-guard
                     (env (s14-public-native-base 1 r2 prior)))
          (:instance s14-reached-product-issue-guard-follows-from-selected-inputs-and-B-fetch-history
                     (issue-rx r2))
          s14-reached-product-window-follows-from-selected-issue-and-native-cursor-history
          (:instance m5d-running-hardware-has-the-source-coordinate (age 2))
          s14-all-34-product-sites-write-the-original-word-on-the-real-age-seven-clock)
    :in-theory (union-theories '(s14-reached-short-cursor-state-p s14-native-arithmetic-history
       acl2::member-of-append binary-append len (:e len) (:e binary-+)
       (:e endp) (:e equal) car-cons cdr-cons)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-reached-34-product-slots-deliver-the-original-transaction-from-age-zero
  (let* ((prior (s14-public-native-high (s14-public-native-high entry 1 r0) 1 r1))
         (env (s14-public-native-base 1 r2 prior))
         (rx-bits (list r2 r3 r4 r5 r6))
         (payload (s14-native-product-issue-payload prior rx-bits))
         (retire (s14-native-arithmetic-history prior rx-bits))
         (decoded (s14-selected-entry-decoded-op pc i j k ell pos))
         (ram (s14-reached-operand-coordinate-ram pc i j k ell pos tape))
         (rom (acl2::stories260k-fixed-rom))
         (snapshot (mv-nth 1 (s14-native-half-clock retire 0 1 retire-rx nil))))
    (implies (and (member-equal pc *s14-native-product-clock-sites*)
                  (s14-reached-short-cursor-state-p pc 0 i j k ell pos limit entry)
                  (s14-reached-arithmetic-tests-pass-p
                    (s14-fast-ready-terms (cadr (nth pc *s14-native-observer-roles*))) env)
                  (implies (member-equal pc *s14-product-sites-using-retained-b*)
                    (and (s14-B-selected-fetch-history-p (s14-native-cold powerup) reset-rx)
                         (equal prior (s14-B-history-actual-state (s14-native-cold powerup) reset-rx))))
                  (equal (s14-genuine-multiply-operands pc payload)
                         (s14-m1-multiply-source-words decoded ram rom tape))
                  (s14-reached-arithmetic-interval-p entry (list r0 r1 r2 r3 r4 r5 r6 retire-rx)))
      (let ((word (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape)))))
        (and (equal (s14-scratch-base-register-word *s14-native-product-mac* retire) word)
             (equal (s14-native-store-result-projection 64 snapshot) word)))))
  :hints (("Goal"
    :use (s14-reached-short-sites-contain-the-fast-and-product-classes
          (:instance s14-reached-short-slot-entry-advances-two-real-clocks-to-issue
                     (samples (list r2 r3 r4 r5 r6 retire-rx)))
          (:instance s14-reached-34-product-slots-deliver-the-original-transaction-at-age-seven
                     (prior (s14-public-native-high (s14-public-native-high entry 1 r0) 1 r1))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
