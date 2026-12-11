(in-package "SV")
(include-book "source-pre-head-special-read-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-fetch-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-the-rotary-site-selects-the-rotary-role-at-its-numbered-operand
  (implies (s03-rotary-site-operand pc)
    (equal (nth (car (s03-rotary-site-operand pc)) (cadr (nth pc *s260-mux-roles*)))
           :rotary))
  :hints (("Goal" :in-theory (enable s03-rotary-site-operand) :do-not-induct t))))

(local (defthmd s03-a-fitted-rotary-rom-row-is-selected-after-the-weight-lane
  (equal (assoc-equal :rotary
           (append (s260-observed-lane weight-enable :weights weight-key weight-word)
                   (list (list :rotary rotary-key rotary-word)) rest))
         (list :rotary rotary-key rotary-word))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane binary-append assoc-equal
                                        car-cons cdr-cons (:e equal) (:e eql) (:e endp) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthm s03-the-rom-lookup-returns-the-certified-rotary-row
  (implies
    (equal (s260-rom-rows pre post)
           (append
            (s260-observed-lane
             (s260-core-pin "weight_read" pre) :weights
             (s260-address-from-pins :weights (s260-core-pin "weight_addr" pre))
             (s260-pin-word (s260-core-pin "weight_q" post) 10 t))
            (list (list :rotary key word))
            (s260-observed-lane
             (s260-pin '("core" "exponential" . "request_valid_i") pre) :exp
             (s260-address-from-pins :exp (s260-pin '("core" "exponential" . "index_i") pre))
             (s260-pin-word (s260-pin '("core" "exponential" . "value_o") post) 31 nil))))
    (equal (assoc-equal :rotary (s260-rom-rows pre post)) (list :rotary key word)))
  :hints (("Goal" :in-theory (enable s03-a-fitted-rotary-rom-row-is-selected-after-the-weight-lane)))
  :rule-classes nil))

(local (defthm s03-the-rotary-row-and-reference-argument-match-at-their-numbered-role
  (implies (and (equal role :rotary) (equal argument (list key word)) (consp key)
                (equal (assoc-equal :rotary (s260-rom-rows pre post)) (list :rotary key word)))
    (s03-role-reports-its-reference-argument-p role argument (s260-source-access-rows nil pre post)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-role-reports-its-reference-argument-p
                                        s03-the-full-physical-read-observer-finds-a-rom-role-in-the-measured-rom-rows
                                        car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(defthmd s03-the-numbered-sampled-rotary-fetch-role-reports-its-measured-reference-word
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (site (s03-rotary-site-operand pc))
       (arg (car site))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and site (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0))
      (s03-role-reports-its-reference-argument-p (nth arg roles) (nth arg args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use (s03-the-rotary-site-selects-the-rotary-role-at-its-numbered-operand
                 (:instance s03-a-reached-pre-head-rotary-operand-is-the-sampled-read-of-its-exact-rom-key
                            (age 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-released-rotary-fetch-uses-the-reached-key-and-reports-its-exact-signed-word
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-rom-lookup-returns-the-certified-rotary-row
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (key (s03-rotary-reference-key pc i pos))
                            (word (acl2::tp-read (s03-rotary-reference-key pc i pos)
                                     (acl2::tp-get :ram sampled) (acl2::stories260k-fixed-rom)
                                     (acl2::tp-get :tape sampled))))
                 (:instance s03-the-rotary-row-and-reference-argument-match-at-their-numbered-role
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (key (s03-rotary-reference-key pc i pos))
                            (word (acl2::tp-read (s03-rotary-reference-key pc i pos)
                                     (acl2::tp-get :ram sampled) (acl2::stories260k-fixed-rom)
                                     (acl2::tp-get :tape sampled)))
                            (role (nth (car (s03-rotary-site-operand pc)) (cadr (nth pc *s260-mux-roles*))))
                            (argument (nth (car (s03-rotary-site-operand pc))
                                        (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))))
           :in-theory (union-theories '(s03-rotary-reference-key car-cons cdr-cons (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
