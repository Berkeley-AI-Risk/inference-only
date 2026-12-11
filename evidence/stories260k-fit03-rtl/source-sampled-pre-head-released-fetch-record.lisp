(in-package "SV")
(include-book "source-sampled-pre-head-fetch-argument-values"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-fetch-types"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-fetch-controls"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-intake-idle-engines"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-write-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-record-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-released-direct-fetch-state-p (prior pin sampled greedy tail shadow dirty marks pc i j k ell pos limit)
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre &) (s03-work-edge env))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (ram (acl2::tp-get :ram sampled))
       (tape (acl2::tp-get :tape sampled)))
    (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
         (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
         (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
         (equal (car pin) 1) (bitp (cadr pin)) (equal (s03-head-contact "cancel" pre) 0)
         (equal (car (s03-service-sampler-state prior)) 0)
         (acl2::m5dp-token-list-p tape) (s03-saved-tape-matches-logical-tape-p tape prior)
         (acl2::s03-scratch-state-ready-p sampled marks)
         (s03-all-marked-scalars-agree-p prior ram marks)
         (s03-marked-ordinary-banks-agree-p prior ram marks)
         (s03-initialized-cache-matches-reference-p cursor prior ram))))

(local (defthmd s03-the-fetch-age-port-is-zero-when-the-measured-cursor-age-is-zero
  (implies (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                  (list 1 0 pc 0 i j k ell pos limit))
    (equal (s03-measured-paths *s03-hold-age-paths* pre) '(0)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths cons-equal car-cons cdr-cons (:e svar) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (operands '(cddr (nth pc *s14-pc-insns*)))
       (roles `(s03-reference-template-read-roles ,operands))
       (args `(s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (rows `(s260-source-access-rows nil ,observed-pre ,observed-post))
       (index `(s03-each-numbered-fetch-role-reports-its-argument-p-witness ,roles ,args ,rows)))
    `(defthmd s03-every-direct-fetch-operand-is-reported-by-the-measured-first-fetch
       (implies (s03-released-direct-fetch-state-p prior pin sampled greedy tail shadow dirty marks pc i j k ell pos limit)
         (s03-each-numbered-fetch-role-reports-its-argument-p ,roles ,args ,rows))
       :hints (("Goal"
                :expand ((s03-each-numbered-fetch-role-reports-its-argument-p ,roles ,args ,rows))
                :use ((:instance s03-the-direct-role-list-has-one-entry-for-each-declared-operand (operands ,operands))
                      (:instance s03-the-measured-first-fetch-reports-the-numbered-sampled-operand (arg ,index))
                      (:instance s03-a-matching-full-fetch-slot-is-a-matching-direct-fetch-slot
                                 (rom ,rom) (arg ,index) (rows ,rows)))
                :in-theory (union-theories '(s03-released-direct-fetch-state-p) (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t))))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (direct-state '(s03-released-direct-fetch-state-p prior pin sampled greedy tail shadow dirty marks pc i j k ell pos limit))
       (operands '(cddr (nth pc *s14-pc-insns*)))
       (roles `(s03-reference-template-read-roles ,operands))
       (suffix '(case (car (nth pc *s14-pc-insns*)) (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))
       (args `(s03-sampled-direct-fetch-arguments (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (rows `(s260-source-access-rows nil ,observed-pre ,observed-post))
       (owner '(acl2::tp-get :owner sampled)))
    `(progn
       (local (defthmd s03-the-measured-first-fetch-has-typed-distinct-rows-covered-by-the-program
         (implies ,direct-state
           (and (alistp ,rows) (s260-observed-read-rows-p ,rows)
                (no-duplicatesp-equal (strip-cars ,rows))
                (subsetp-equal (strip-cars ,rows) ,roles)))
         :hints (("Goal"
                  :use (s03-every-direct-fetch-operand-is-reported-by-the-measured-first-fetch
                        (:instance s03-the-sampled-direct-fetch-arguments-have-the-address-types-of-the-fitted-direct-roles
                                   (rom ,rom))
                        (:instance s03-an-age-zero-observation-lists-exactly-the-distinct-required-direct-fetch-banks
                                   (rom ,rom))
                        s03-each-pre-head-fetch-inventory-has-exactly-the-distinct-direct-memory-roles
                        (:instance s03-the-complete-physical-reads-form-an-alist-for-every-observation
                                   (pre ,observed-pre) (post ,observed-post))
                        (:instance s03-the-aligned-reference-fetch-list-and-direct-roles-have-the-same-length
                                   (rom ,rom))
                        (:instance s03-covered-distinct-fetch-rows-have-the-types-of-the-numbered-reference-arguments
                                   (roles ,roles) (args ,args) (rows ,rows)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-measured-first-fetch-uses-the-current-roles-with-no-write-or-launch
         (implies (and ,direct-state
                       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
           (and (equal (s260-core-pin "pc" ,observed-pre) pc)
                (equal (cadr (nth pc *s260-mux-roles*)) (append ,roles ,suffix))
                (equal (s260-issued-computation ,observed-pre ,observed-post) nil)
                (equal (s260-source-access-rows t ,observed-pre ,observed-post)
                       (s260-tape-row t ,observed-pre ,observed-post))))
         :hints (("Goal"
                  :use ((:instance s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count
                                   (rom ,rom) (age 0))
                        (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                                   (rom ,rom) (age 0))
                        s03-the-released-direct-fetch-observer-names-the-actual-pc-and-does-not-issue-or-store
                        (:instance s03-a-released-pre-head-intake-clock-observes-no-busy-engine-before-or-after-the-edge
                                   (age 0) (common (s260-source-configuration)))
                        (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                                   (pins pin) (common (s260-source-configuration)))
                        (:instance s03-the-fetch-age-port-is-zero-when-the-measured-cursor-age-is-zero (pre ,pre))
                        (:instance s03-the-measured-age-zero-clock-has-no-core-write-rows (env ,env)))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p s03-reference-instruction-read-roles
                                               car-cons cdr-cons (:e equal) (:e member-equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-the-released-first-fetch-clock-matches-the-sampled-reference-read-events
         (implies (and ,direct-state
                       (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider prior))
                       (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root prior)))
           (acl2::tp-v2-effects-okp (mv-nth 1 (acl2::ts-core-clock ,rom sampled))
             (mv-nth 1 (s03-observed-core-edge prior pin ,owner earlier-reads))))
         :hints (("Goal"
                  :use (s03-every-direct-fetch-operand-is-reported-by-the-measured-first-fetch
                        s03-the-measured-first-fetch-has-typed-distinct-rows-covered-by-the-program
                        s03-the-measured-first-fetch-uses-the-current-roles-with-no-write-or-launch
                        (:instance s03-the-aligned-reference-fetch-list-and-direct-roles-have-the-same-length (rom ,rom))
                        (:instance s03-the-complete-measured-fetch-record-obeys-v2-for-matching-direct-operands
                                   (pre ,observed-pre) (post ,observed-post)
                                   (direct-roles ,roles) (later-roles ,suffix) (args ,args) (owner ,owner)))
                  :expand ((s03-observed-core-edge prior pin ,owner earlier-reads))
                  :in-theory (union-theories '(s03-released-direct-fetch-state-p mv-nth car-cons cdr-cons
                                               (:e zp) (:e binary-+) (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
