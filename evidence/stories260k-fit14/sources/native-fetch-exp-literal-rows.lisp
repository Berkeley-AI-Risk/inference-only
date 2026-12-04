(in-package "SV")

(include-book "native-fetch-exp-observer-meaning" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-fetch-exp-literal-source" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(local
 (defthmd s14-fetch-exp-unsigned-test-for-a-known-response
   (implies (unsigned-byte-p 31 (svex-eval term env))
     (equal (svex-eval (s14-public-unsigned-check 31 term) env) -1))
   :hints (("Goal"
     :in-theory (enable s14-public-unsigned-check svex-eval svexlist-eval svex-apply
                        4vec-< 4vec-p 4vec->upper 4vec->lower 2vec->val 2vec-p bool->vec
                        4vec-bitand 4vec-bitnot 3vec-bitnot 3vec-bitand
                        unsigned-byte-p integer-range-p) :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-risen-response-term-reads-the-real-clock
   (implies (bitp rx)
     (equal (svex-eval (s14-fetch-exp-response-parent-risen-term)
                       (s14-public-native-base 1 rx prior))
            (svex-eval (m5d-vg-pack (m5d-vg-exp-contacts 31))
                       (s14-public-native-high prior 1 rx))))
   :hints (("Goal"
     :use ((:instance s14-public-rising-form-meaning
             (rhs (svex-subst (m5d-vg-pack (m5d-vg-exp-contacts 31)) (car (s14-machine-tables))))
             (seq (car (s14-machine-tables)))
             (params (cadddr (s14-machine-tables))) (rst 1))
           s14-public-static-params-are-an-env)
     :in-theory (union-theories '(s14-fetch-exp-response-parent-risen-term
             s14-public-native-base s14-public-native-high s14-native-observed-rise
             s14-native-half-clock s14-public-base-env svex-eval-of-svex-subst
             (:e bitp) (:e mv-nth) mv-nth (:e zp) car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-either-strobe-is-an-observer-pin
   (implies (booleanp endpoint)
     (s14-snapshot-listed-wire (nth 2 (s14-fetch-exp-lane endpoint))
                              (s14-snapshot-extra-table) (cadr (s14-machine-tables))))
   :hints (("Goal" :cases ((equal endpoint t))
     :in-theory (union-theories '((:e s14-snapshot-listed-wire) (:e s14-fetch-exp-lane)
                (:e s14-snapshot-extra-table) (:e s14-machine-tables) (:e nth)
                (:e car) (:e cdr) (:e equal) booleanp)
             (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-strobes-agree-with-the-real-clock
   (implies (and (booleanp endpoint) (bitp bit))
     (iff (equal (svex-eval (s14-fetch-exp-enable-term endpoint)
                            (s14-public-native-base 1 rx prior)) bit)
          (equal (s14-probe-bit (nth 2 (s14-fetch-exp-lane endpoint))
                                (s14-public-native-pre prior 1 rx)) bit)))
   :hints (("Goal"
     :use (s14-fetch-exp-either-strobe-is-an-observer-pin
           (:instance s14-snapshot-any-listed-wire-is-the-literal-observer-sample
                       (wire (nth 2 (s14-fetch-exp-lane endpoint))) (rst 1)))
     :in-theory (union-theories '(s14-fetch-exp-enable-term s14-event-routed-one-base
          s14-event-routed-one-pre s14-snapshot-observation-bit bitp (:e equal))
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-low-address-is-the-observed-twelve-bit-word
   (equal (s14-probe-word (nth 4 (s14-fetch-exp-lane nil))
                          (s14-public-native-pre prior 1 rx))
          (s14-snapshot-classify-strobes
            (svex-eval (s14-fetch-exp-observer-index-term) (s14-public-native-base 1 rx prior))))
   :hints (("Goal"
     :use ((:instance s14-effect-compiled-data-and-address-contacts-preserve-every-observer-digit
                (wires (nth 4 (s14-fetch-exp-lane nil))) (rst 1)))
     :in-theory (union-theories '(s14-fetch-exp-observer-index-term (:e s14-fetch-exp-lane)
             (:e s14-effect-word-contacts-listed) (:e nth))
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-fetch-exp-post-projection-has-no-required-state-mask
   (svex-env-boolmasks-ok env nil)
   :hints (("Goal" :in-theory (enable svex-env-boolmasks-ok svar-boolmasks-lookup 4vec-boolmaskp)))))

(local
 (defthmd s14-fetch-exp-low-word-is-the-observed-31-bit-word
   (let* ((env (s14-public-native-base 1 rx prior))
          (response (svex-eval (s14-fetch-exp-response-parent-risen-term) env)))
     (implies (and (bitp rx) (unsigned-byte-p 31 response))
       (equal (s14-probe-word (nth 6 (s14-fetch-exp-lane nil))
                              (s14-public-native-post prior 1 rx)) response)))
   :hints (("Goal"
     :use ((:instance s14-fetch-exp-unsigned-test-for-a-known-response
                (term (s14-fetch-exp-response-parent-risen-term))
                (env (s14-public-native-base 1 rx prior)))
           (:instance s14-fetch-exp-compiled-observer-matches-the-chosen-response-terms (n 4))
           (:instance s14-fetch-compiled-post-vector-preserves-the-observer-word
                (wires (nth 6 (s14-fetch-exp-lane nil)))))
     :in-theory (union-theories '(s14-fetch-exp-observer-terms s14-fetch-exp-observer-masks
              s14-fetch-exp-response-observer-term unsigned-byte-p integer-range-p natp
              s14-snapshot-classify-strobes s14-fetch-exp-post-projection-has-no-required-state-mask
              (:e s14-fetch-post-contacts-listed) (:e s14-fetch-exp-lane) (:e expt)
              (:e nth) (:e car) (:e cdr) (:e equal) car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defun s14-fetch-literal-bits-p (wires)
   (if (endp wires) t
     (and (bitp (car wires)) (s14-fetch-literal-bits-p (cdr wires))))))

(local
 (defthmd s14-fetch-a-literal-bit-needs-no-snapshot
   (implies (bitp bit) (equal (s14-probe-bit bit snapshot) bit))
   :hints (("Goal" :in-theory (enable s14-probe-bit)))))

(local
 (defthmd s14-fetch-literal-bits-need-no-snapshot
   (implies (s14-fetch-literal-bits-p wires)
     (equal (s14-probe-word wires snapshot) (s14-probe-word wires nil)))
   :hints (("Goal" :induct (s14-probe-word wires snapshot)
     :in-theory (union-theories '(s14-fetch-literal-bits-p s14-probe-word
                s14-fetch-a-literal-bit-needs-no-snapshot car-cons cdr-cons)
            (theory 'minimal-theory))))))

(local
 (defthmd s14-fetch-exp-endpoint-row-has-its-fixed-address-and-value
   (and (equal (s14-lane-address (s14-fetch-exp-lane t) nil pre) '(:rom :exp 0 0 4096))
        (equal (s14-lane-word (s14-fetch-exp-lane t) nil post) 121))
   :hints (("Goal"
     :use ((:instance s14-fetch-literal-bits-need-no-snapshot
                     (wires (nth 4 (s14-fetch-exp-lane t))) (snapshot pre))
           (:instance s14-fetch-literal-bits-need-no-snapshot
                     (wires (nth 6 (s14-fetch-exp-lane t))) (snapshot post)))
     :in-theory (union-theories '(s14-lane-address s14-lane-word s14-probe-address
               natp nfix (:e s14-fetch-exp-lane) (:e s14-fetch-literal-bits-p)
               (:e s14-probe-word) (:e nth) (:e equal) (:e natp) (:e binary-+)
               (:e member-eq) (:e member-equal) (:e car) (:e cdr) car-cons cdr-cons)
           (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-exp-row-carries-the-clamped-address-and-original-value
  (let* ((at (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)))
         (endpoint (equal at 4096))
         (lane (s14-fetch-exp-lane endpoint))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (address (list :rom :exp 0 0 at)))
    (implies (s14-fetch-exp-qualified-request-p prior rx)
      (and (equal (s14-probe-bit (nth 2 lane) pre) 1)
           (equal (s14-probe-bit (nth 2 (s14-fetch-exp-lane (not endpoint))) pre) 0)
           (equal (s14-lane-address lane nil pre) address)
           (equal (s14-lane-word lane nil post)
                  (acl2::tp-read address ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
    :cases ((equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096))
    :use (s14-fetch-exp-miter-term-values s14-fetch-exp-registered-low-response
          s14-fetch-exp-risen-response-term-reads-the-real-clock
          s14-fetch-exp-low-address-is-the-observed-twelve-bit-word
          s14-fetch-exp-low-word-is-the-observed-31-bit-word
          (:instance s14-fetch-exp-endpoint-row-has-its-fixed-address-and-value
                     (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx)))
          (:instance s14-fetch-exp-strobes-agree-with-the-real-clock (endpoint t) (bit 1))
          (:instance s14-fetch-exp-strobes-agree-with-the-real-clock (endpoint nil) (bit 1))
          (:instance s14-fetch-exp-strobes-agree-with-the-real-clock (endpoint t) (bit 0))
          (:instance s14-fetch-exp-strobes-agree-with-the-real-clock (endpoint nil) (bit 0))
          (:instance s14-fetch-exp-indexed-table-word-is-the-original-read
                     (index (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx))))
          (:instance s14-exp-index-bounds (a (s14-fetch-exp-operand-bits prior rx)))
          s14-exp-endpoint-121)
    :in-theory (union-theories '(s14-fetch-exp-qualified-request-p s14-lane-word s14-lane-address
        s14-probe-address s14-snapshot-classify-strobes
        acl2::commutativity-of-+ acl2::unicity-of-0 acl2::fix
        unsigned-byte-p integer-range-p natp nfix (:e equal) (:e bitp) (:e booleanp) (:e unary--) (:e binary-+)
        (:e s14-fetch-exp-lane) (:e s14-probe-word) (:e nth) (:e car) (:e cdr)
        (:e member-eq) (:e member-equal) (:e consp) (:e expt) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defund s14-fetch-exp-operand-matches-the-original-read (prior rx ref)
  (equal (logext 64 (s14-fetch-exp-operand-bits prior rx))
         (acl2::tp-read '(:a) (acl2::tp-get :ram ref)
                        (acl2::stories260k-fixed-rom) (acl2::tp-get :tape ref))))

(defthmd s14-fit14-exp-row-routes-the-literal-original-age-one-argument
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view))
         (endpoint (equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096))
         (pre (s14-public-native-pre prior 1 rx))
         (post (s14-public-native-post prior 1 rx))
         (rom (acl2::stories260k-fixed-rom)))
    (implies (and (s14-fetch-exp-qualified-request-p prior rx)
                  (s14-fetch-exp-operand-matches-the-original-read prior rx ref)
                  (s14-fetch-reference-cursor-aligned-p prior ref)
                  (or (equal pc 48) (equal pc 76)) (equal (nth 3 view) 1))
      (s14-fetch-each-argument-routed-p '(:exp)
        (s14-active-physical-rows (list (s14-fetch-exp-lane endpoint))
                                 (if endpoint 45 44) nil pre post)
        (s14-fetch-m1-phase-arguments ref rom))))
  :hints (("Goal"
    :cases ((equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096))
    :use (s14-fetch-literal-age-one-lut-phase-is-its-clamped-exp-read
          (:instance s14-fit14-exp-row-carries-the-clamped-address-and-original-value
                     (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref)))
          (:instance s14-fetch-one-active-row-routes-its-original-address-and-value
                     (lane (s14-fetch-exp-lane
                             (equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096)))
                     (lane-id (if (equal (s14-exp-index-of (s14-fetch-exp-operand-bits prior rx)) 4096) 45 44))
                     (family :exp) (arg (s14-fetch-exp-reference-argument ref))
                     (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))))
    :in-theory (union-theories '(s14-fetch-exp-operand-matches-the-original-read
        s14-fetch-exp-reference-argument s14-exp-index-of min max nfix (:type-prescription logext)
        (:e s14-fetch-exp-lane) (:e equal) (:e atom) (:e car) (:e cdr) car-cons cdr-cons)
        (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
