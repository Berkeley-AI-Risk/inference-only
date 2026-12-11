(in-package "SV")
(include-book "source-sampled-pre-head-cache-half-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-read-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-attention-read-template-places-the-correct-cache-bank-third
  (let* ((pc (if (eq bank :kc) 43 51))
         (operands (cddar decoded))
         (template (nth 2 operands))
         (key (acl2::tp-address template (cadr decoded))))
    (implies (and (member-equal bank '(:kc :vc)) (equal (car decoded) (nth pc *s14-pc-insns*)))
      (and (equal (nth 2 (cadr (nth pc *s260-mux-roles*))) bank)
           (< 2 (len operands)) (consp template)
           (equal (s03-ordinary-reference-read-keys bank operands (cadr decoded)) (list key))
           (equal (acl2::tp-read key ram rom tape) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal" :cases ((eq bank :kc))
           :in-theory (e/d (acl2::tp-address acl2::tp-read s03-ordinary-reference-read-keys nth member-equal)
                           (acl2::tp-indices acl2::tp-index acl2::tp-get))
           :do-not-induct t))))

(local (defthmd s03-one-half-of-a-binary-cache-address-is-selected
  (equal (append (if (equal (acl2::logbit 14 address) 0) (list row) nil)
                 (if (equal (acl2::logbit 14 address) 1) (list row) nil))
         (list row))
  :hints (("Goal" :cases ((equal (acl2::logbit 14 address) 0))
           :in-theory (enable acl2::logbit bitp)
           :do-not-induct t))))

(defthmd s03-the-numbered-sampled-cache-fetch-role-reports-its-measured-reference-word
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and (member-equal bank '(:kc :vc))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (s03-role-reports-its-reference-argument-p (nth 2 roles) (nth 2 args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (age 0) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-the-attention-read-template-places-the-correct-cache-bank-third
                            (decoded (acl2::s03-sampled-decoded-instruction sampled)) (ram (acl2::tp-get :ram sampled))
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg 2) (acl2::rom rom) (acl2::sampled sampled))
                 (:instance s03-an-active-sampled-cache-read-selects-one-initialized-reference-key
                            (age 0) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-a-released-cache-fetch-half-reports-only-its-selected-sampled-reference-read
                            (half 0) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-a-released-cache-fetch-half-reports-only-its-selected-sampled-reference-read
                            (half 1) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-one-half-of-a-binary-cache-address-is-selected
                            (address (s14-flat-address (list bank ell j (+ (* 8 (logtail 1 i)) k))))
                            (row (list bank (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                    (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                  (acl2::tp-get :ram sampled) nil nil))))
                 (:instance s03-the-combined-observer-looks-up-the-selected-read-from-the-two-physical-cache-halves
                            (key (list bank ell j (+ (* 8 (logtail 1 i)) k)))
                            (value (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                  (acl2::tp-get :ram sampled) nil nil))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :cases ((eq bank :kc))
           :in-theory (set-difference-theories
                        (union-theories '(s03-role-reports-its-reference-argument-p member-equal car-cons cdr-cons cons-equal
                                          (:e bitp) (:e <) (:e natp) (:e nth) (:e equal) (:e consp) (:e binary-append))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
