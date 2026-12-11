(in-package "SV")
(include-book "source-pre-head-observed-ordinary-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-ordinary-reference-width"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observer-reference-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-pre-head-scratch-clocks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-numbered-ordinary-read-belongs-to-its-banks-decoded-read-list
  (let* ((template (nth arg operands))
         (bank (car template)))
    (implies (and (natp arg) (< arg (len operands)))
      (member-equal (acl2::tp-address template indexes) (s03-ordinary-reference-read-keys bank operands indexes))))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (nth s03-ordinary-reference-read-keys member-equal)
                           (acl2::tp-address))))))

(local (defthmd s03-a-numbered-template-selects-its-read-role-before-the-dedicated-indexed-operands
  (implies (and (natp arg) (< arg (len operands)))
    (equal (nth arg (append (s03-reference-template-read-roles operands) extra))
           (let ((operand (nth arg operands)))
             (if (consp operand) (s14-read-bank operand) :immediate))))
  :hints (("Goal" :induct (nth arg operands)
           :in-theory (e/d (s03-reference-template-read-roles nth len binary-append)
                           (s14-read-bank))))))

(local (defthmd s03-an-ordinary-template-names-a-real-read-role-and-a-scratch-key
  (b* ((bank (car template)) (key (acl2::tp-address template indexes)))
    (implies (s03-ordinary-reference-bank-row bank)
      (and (consp template) (consp key)
           (equal (s14-read-bank template) bank)
           (not (eq bank :immediate)) (not (eq bank :unobserved-enable))
           (equal (acl2::tp-read key ram rom tape) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :in-theory (e/d (s03-ordinary-reference-bank-row assoc-equal s14-read-bank acl2::tp-address
                            acl2::tp-read car-cons cdr-cons)
                           (acl2::tp-get acl2::tp-indices))
           :do-not-induct t))))

(local (defthmd s03-a-numbered-ordinary-reference-operand-selects-its-fitted-observer-role
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (bank (car (nth arg operands)))
       (cursor (list 1 0 pc age i j k ell pos limit)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (natp arg) (< arg (len operands)) (s03-ordinary-reference-bank-row bank))
      (equal (nth arg (cadr (nth pc *s260-mux-roles*))) bank)))
  :hints (("Goal"
           :use (s03-the-fitted-pre-head-observer-uses-the-reference-order-and-direct-operand-count
                 (:instance s03-an-ordinary-template-names-a-real-read-role-and-a-scratch-key
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-a-numbered-template-selects-its-read-role-before-the-dedicated-indexed-operands
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (extra (case (caar (acl2::s03-sampled-decoded-instruction sampled))
                                      (:embed '(:weights)) (:lut '(:exp)) (otherwise nil)))))
           :in-theory (union-theories '(s03-reference-instruction-read-roles car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-ready-sampled-memory-has-ready-operands-in-the-decoded-coordinate-environment
  (let ((decoded (acl2::s03-sampled-decoded-instruction sampled)))
    (implies (and (consp (acl2::tp-get :plan sampled))
                  (acl2::s03-scratch-state-ready-p sampled marks))
      (acl2::s14-ready-scratch-args (cddar decoded) (cadr decoded) marks)))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-a-ready-common-reference-engine-has-a-defined-scratch-read-for-each-decoded-operand
                            (acl2::engine-state sampled) (acl2::marks marks)))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-instruction) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-ready-ordinary-operands-remain-ready-under-the-equivalent-numbered-coordinates
  (implies (and (acl2::s03-normalized-reference-index-environments-agree-p actual numbered)
                (acl2::s14-ready-scratch-args operands actual marks))
    (acl2::s14-ready-scratch-args operands numbered marks))
  :hints (("Goal"
           :use ((:instance acl2::s03-equal-reference-coordinates-have-the-same-defined-operand-requirements
                            (acl2::left actual) (acl2::right numbered)
                            (acl2::operands operands) (acl2::marks marks)))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthmd s03-the-numbered-ordinary-scratch-fetch-role-reports-the-actual-reference-key-and-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (bank (car (nth arg operands)))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*)))
       (ram (acl2::tp-get :ram sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::s03-scratch-state-ready-p sampled marks)
                  (s03-marked-ordinary-banks-agree-p prior ram marks)
                  (natp arg) (< arg (len operands)) (s03-ordinary-reference-bank-row bank))
      (s03-role-reports-its-reference-argument-p (nth arg roles) (nth arg args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use ((:instance s03-a-numbered-ordinary-reference-operand-selects-its-fitted-observer-role
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-an-ordinary-template-names-a-real-read-role-and-a-scratch-key
                            (template (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (indexes (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (ram (acl2::tp-get :ram sampled)) (rom (acl2::stories260k-fixed-rom))
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-a-numbered-ordinary-read-belongs-to-its-banks-decoded-read-list
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled))))
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 s03-a-ready-sampled-memory-has-ready-operands-in-the-decoded-coordinate-environment
                 (:instance s03-ready-ordinary-operands-remain-ready-under-the-equivalent-numbered-coordinates
                            (operands (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (actual (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (numbered (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::sampled sampled) (acl2::arg arg))
                 (:instance stories260k-fit03-each-numbered-ordinary-sampled-scratch-operand-fits-its-signed-source-lane
                            (rom (acl2::stories260k-fixed-rom)) (age 0))
                 (:instance s03-the-physical-ordinary-fetch-row-selects-the-marked-reference-key-and-signed-word
                            (bank (car (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                            (key (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (ram (acl2::tp-get :ram sampled))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-role-reports-its-reference-argument-p
                                          acl2::s03-numbered-site-index-environment
                                          car-cons cdr-cons (:e consp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
