(in-package "SV")
(include-book "source-pre-head-direct-fetch-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-direct-fetch-inventory"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-direct-fetch-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-ordinary-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-scalar-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-cache-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-released-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-rotary-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-observed-trained-role"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-first-numbered-fetch-slot-is-the-head-of-the-list
  (equal (nth 0 x) (car x))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-an-immediate-direct-operand-needs-no-memory-row
  (b* ((cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled))
                  (natp pc) (< pc 98) (natp arg) (< arg (len operands))
                  (not (consp (nth arg operands))) (not (member-equal :immediate (strip-cars rows))))
      (s03-role-reports-its-reference-argument-p (nth arg roles) (nth arg args) rows)))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments (age 0))
                 s03-a-direct-fetch-operand-selects-the-same-role-with-or-without-the-indexed-suffix
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg arg) (acl2::rom rom) (acl2::sampled sampled))
                 (:instance s260-lookup-missing-if-the-read-bank-is-absent (bank :immediate)))
           :in-theory (union-theories '(s03-role-reports-its-reference-argument-p car-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

; Discharge each operand class in a separate ACL2 event so that proving
; one measured read never opens the hypotheses of unrelated bank proofs.
(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (env '(s03-source-edge-environment prior pin (s260-source-configuration)))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (post `(mv-nth 2 (s03-work-edge ,env)))
       (observed-pre `(mv-nth 0 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (observed-post `(mv-nth 1 (s03-core-effect-probe-pair ,env ,pre ,post)))
       (rows `(s260-source-access-rows nil ,observed-pre ,observed-post))
       (cursor '(list 1 0 pc 0 i j k ell pos limit))
       (operands '(cddr (nth pc *s14-pc-insns*)))
       (operand `(nth arg ,operands))
       (bank `(car ,operand))
       (ram '(acl2::tp-get :ram sampled))
       (tape '(acl2::tp-get :tape sampled))
       (args `(cadr (acl2::s03-sampled-decoded-transaction ,rom sampled)))
       (roles '(cadr (nth pc *s260-mux-roles*)))
       (boundary
        `((s14-progress-domain ,cursor) (equal (s03-pre-head-saved-cursor prior) ,cursor)
          (s03-sampled-source-cursor-aligned-p prior ,rom sampled greedy tail shadow dirty)
          (natp pc) (< pc 98) (consp (acl2::tp-get :plan sampled))
          (equal (car pin) 1) (bitp (cadr pin)) (equal (s03-head-contact "cancel" ,pre) 0)
          (equal (car (s03-service-sampler-state prior)) 0)
          (acl2::m5dp-token-list-p ,tape) (s03-saved-tape-matches-logical-tape-p ,tape prior)
          (acl2::s03-scratch-state-ready-p sampled marks)
          (s03-all-marked-scalars-agree-p prior ,ram marks)
          (s03-marked-ordinary-banks-agree-p prior ,ram marks)
          (s03-initialized-cache-matches-reference-p ,cursor prior ,ram)
          (natp arg) (< arg (len ,operands))))
       (conclusion `(s03-role-reports-its-reference-argument-p (nth arg ,roles) (nth arg ,args) ,rows))
       (template `(:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                              (age 0) (rom ,rom)))
       (classes
        `((s03-an-immediate-first-fetch-operand-reports-its-reference-argument
           ((not (consp ,operand)))
           (s03-each-pre-head-fetch-inventory-has-exactly-the-distinct-direct-memory-roles
            (:instance s03-an-age-zero-observation-lists-exactly-the-distinct-required-direct-fetch-banks
                       (rom ,rom))
            (:instance s03-an-immediate-direct-operand-needs-no-memory-row (rom ,rom) (rows ,rows))))
          (s03-an-ordinary-first-fetch-operand-reports-its-reference-argument
           ((s03-ordinary-reference-bank-row ,bank))
           (,template s03-the-numbered-ordinary-scratch-fetch-role-reports-the-actual-reference-key-and-word))
          (s03-a-scalar-first-fetch-operand-reports-its-reference-argument
           ((s03-scalar-bank-row ,bank) (equal ,operand (list ,bank)))
           (,template
            (:instance s03-the-numbered-sampled-scalar-fetch-role-reports-the-actual-reference-key-and-word
                       (bank ,bank))))
          (s03-the-opening-tape-fetch-operand-reports-its-reference-argument
           ((equal pc 0) (equal arg 0))
           (s03-a-released-opening-fetch-observes-the-actual-token-on-the-sampled-reference-tape))
          (s03-a-trained-first-fetch-operand-reports-its-reference-argument
           ((member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (equal arg 1))
           ((:instance s03-the-numbered-sampled-trained-fetch-role-reports-its-measured-reference-coefficient
                       (pins pin))))
          (s03-a-rotary-first-fetch-operand-reports-its-reference-argument
           ((s03-rotary-site-operand pc) (equal arg (car (s03-rotary-site-operand pc))))
           (s03-the-numbered-sampled-rotary-fetch-role-reports-its-measured-reference-word))
          (s03-the-key-cache-fetch-operand-reports-its-reference-argument
           ((equal pc 43) (equal arg 2))
           ((:instance s03-the-numbered-sampled-cache-fetch-role-reports-its-measured-reference-word
                       (rom ,rom) (bank :kc))))
          (s03-the-value-cache-fetch-operand-reports-its-reference-argument
           ((equal pc 51) (equal arg 2))
           ((:instance s03-the-numbered-sampled-cache-fetch-role-reports-its-measured-reference-word
                       (rom ,rom) (bank :vc))))))
       (rules '(s03-the-first-numbered-fetch-slot-is-the-head-of-the-list
                car-cons cdr-cons (:e bitp) (:e equal) (:e member-equal) (:e nth)))
       (case-events
        (loop$ for branch in classes collect
          `(local (defthm ,(car branch)
             (implies (and ,@boundary ,@(cadr branch)) ,conclusion)
             :hints (("Goal"
                      :use ,(caddr branch)
                      :in-theory (union-theories ',rules (theory 'minimal-theory))
                      :do-not '(preprocess)
                      :do-not-induct t))
             :rule-classes nil)))))
    `(progn
       ,@case-events
       (defthmd s03-the-measured-first-fetch-reports-the-numbered-sampled-operand
         (implies (and ,@boundary) ,conclusion)
         :hints (("Goal"
                  :use (s03-each-numbered-direct-fetch-operand-has-a-checked-source-read-class
                        ,@(strip-cars classes))
                  :in-theory (union-theories '(s03-direct-fetch-operand-class-checked-p
                                               car-cons cdr-cons (:e equal))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))))
