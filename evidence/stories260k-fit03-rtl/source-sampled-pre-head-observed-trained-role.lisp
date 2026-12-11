(in-package "SV")
(include-book "source-pre-head-special-read-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-weight-observed-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-trained-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-each-direct-trained-fetch-site-uses-weights-as-its-second-role
  (implies (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
    (and (equal (nth 1 (cadr (nth pc *s260-mux-roles*))) :weights) (< pc 98)))
  :hints (("Goal" :in-theory (enable member-equal) :do-not-induct t))))

(local (defthmd s03-a-reaching-cursor-provides-the-fitted-trained-fetch-coordinate-widths
  (implies (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
    (and (unsigned-byte-p 8 pc) (unsigned-byte-p 10 i) (unsigned-byte-p 10 j)
         (unsigned-byte-p 3 ell)))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
           :in-theory (union-theories '(nth car-cons cdr-cons eql (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-measured-weight-row-at-the-front-of-a-list-is-the-weight-lookup
  (implies (equal (car rows) (list :weights key word))
    (equal (assoc-equal :weights rows) (list :weights key word)))
  :hints (("Goal" :cases ((consp rows))
           :expand ((assoc-equal :weights rows))
           :in-theory (union-theories '(atom car-cons cdr-cons acl2::default-car
                                        (:e equal) (:e consp)) (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-numbered-sampled-trained-fetch-role-reports-its-measured-reference-coefficient
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth pc *s260-mux-roles*))))
    (implies (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pins) 1)
                  (equal (s03-head-contact "cancel" pre) 0))
      (s03-role-reports-its-reference-argument-p (nth 1 roles) (nth 1 args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use (s03-each-direct-trained-fetch-site-uses-weights-as-its-second-role
                 s03-a-reaching-cursor-provides-the-fitted-trained-fetch-coordinate-widths
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 0) (pin pins) (common (s260-source-configuration)))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))) (age 0) (live 1))
                 (:instance s03-a-reached-pre-head-trained-weight-is-the-second-argument-of-the-sampled-reference-transaction
                            (age 0) (token (s03-head-contact "token_operand"
                                       (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                 (:instance s03-the-first-observed-rom-row-is-the-trained-word-for-the-measured-weight-fetch
                            (lane i) (column j) (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))
                            (token (s03-head-contact "token_operand"
                                     (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                            (arg0 (s03-head-contact "arg0"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-role-reports-its-reference-argument-p
                                          s03-the-full-physical-read-observer-finds-a-rom-role-in-the-measured-rom-rows
                                          s03-a-measured-weight-row-at-the-front-of-a-list-is-the-weight-lookup
                                          member-equal s03-pre-head-trained-weight-key car-cons cdr-cons
                                          (:e equal) (:e consp) (:e bitp) (:e <) (:e unsigned-byte-p) (:e nth))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
