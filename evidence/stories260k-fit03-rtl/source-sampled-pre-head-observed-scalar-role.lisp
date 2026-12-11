(in-package "SV")
(include-book "source-pre-head-observed-scalar-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-scalar-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-scalar-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-direct-template-selects-its-numbered-role-before-an-indexed-suffix
  (implies (and (natp arg) (< arg (len operands)))
    (equal (nth arg (append (s03-reference-template-read-roles operands) extra))
           (let ((operand (nth arg operands)))
             (if (consp operand) (s14-read-bank operand) :immediate))))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (s03-reference-template-read-roles nth len binary-append)
                           (s14-read-bank))))))

(local (defthmd s03-a-named-scalar-operand-selects-a-distinct-real-read-role
  (implies (s03-scalar-bank-row bank)
    (and (equal (s14-read-bank (list bank)) bank)
         (not (eq bank :immediate))
         (not (eq bank :unobserved-enable))))
  :hints (("Goal"
           :in-theory (enable s03-scalar-bank-row s14-read-bank assoc-equal)
           :do-not-induct t))))

(local (defthmd s03-a-numbered-reference-scalar-selects-its-bank-in-the-fitted-observer
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)) (s03-scalar-bank-row bank)
                  (equal (nth arg operands) (list bank)))
      (equal (nth arg (cadr (nth pc *s260-mux-roles*))) bank)))
  :hints (("Goal"
           :use (s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count
                 s03-a-named-scalar-operand-selects-a-distinct-real-read-role
                 (:instance s03-a-direct-template-selects-its-numbered-role-before-an-indexed-suffix
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (extra (case (caar (acl2::s03-sampled-decoded-instruction sampled))
                                      (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))
           :in-theory (union-theories '(s03-reference-instruction-read-roles car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-numbered-sampled-scalar-fetch-role-reports-the-actual-reference-key-and-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (ram (acl2::tp-get :ram sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-all-marked-scalars-agree-p prior ram marks)
                  (natp arg) (< arg (len operands)) (s03-scalar-bank-row bank)
                  (equal (nth arg operands) (list bank)))
      (s03-role-reports-its-reference-argument-p (nth arg roles) (nth arg args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use ((:instance s03-a-numbered-reference-scalar-selects-its-bank-in-the-fitted-observer
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 s03-a-named-scalar-operand-selects-a-distinct-real-read-role
                 (:instance s03-a-numbered-sampled-scalar-argument-is-its-marked-source-bank-word
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-the-reached-sampled-pre-head-transaction-fits-the-original-scalar-lanes
                            (age 0))
                 (:instance s03-a-sampled-reference-scalar-argument-of-a-fitting-transaction-is-within-its-physical-width
                            (transaction (acl2::s03-sampled-decoded-transaction
                                           (acl2::stories260k-fixed-rom) sampled)))
                 (:instance s03-the-physical-scalar-fetch-row-contains-the-ready-reference-scalar-key-and-word
                            (common (s260-source-configuration)) (ram (acl2::tp-get :ram sampled))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-role-reports-its-reference-argument-p
                                          car-cons cdr-cons (:e consp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
