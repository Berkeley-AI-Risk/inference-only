(in-package "SV")
(include-book "source-pre-head-observed-ordinary-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-scalar-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-local-retirement-fold"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-widths"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-retirement-destination"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-an-inventory-row-is-the-unique-model-row-for-a-scalar-scratch-or-cache-bank
  (let ((bank (car row)))
    (implies (member-equal row *s14-model-banks*)
      (and (equal (assoc-equal bank *s14-model-banks*) row)
           (or (s03-scalar-bank-row bank) (s03-ordinary-reference-bank-row bank)
               (member-equal bank '(:kc :vc))))))
  :hints (("Goal"
           :in-theory (union-theories '(member-equal s03-scalar-bank-row s03-ordinary-reference-bank-row
                                        (:e assoc-equal) car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-local-retirement-rows-leave-cache-banks-to-the-physical-plane-observer
  (implies (member-equal (car row) '(:kc :vc))
    (equal (s260-local-bank-rows (list row) t pre post) nil))
  :hints (("Goal"
           :expand ((s260-local-bank-rows (list row) t pre post)
                    (s260-local-bank-rows nil t pre post))
           :in-theory (union-theories '(car-cons cdr-cons (:e equal) (:e s260-local-bank-rows))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-each-fitted-local-retirement-lane-is-the-sampled-reference-write-at-that-bank
  (b* ((rom (acl2::stories260k-fixed-rom))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (dst (nth 2 transaction))
       (value (nth 3 transaction))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (and (member-equal row *s14-model-banks*)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (equal (s03-head-contact "result" pre) (loghead 64 value)))
      (equal (s260-local-bank-rows (list row) t observed-pre observed-post)
             (s03-expected-local-retirement-lane (car row) dst value))))
  :hints (("Goal"
           :use (s03-an-inventory-row-is-the-unique-model-row-for-a-scalar-scratch-or-cache-bank
                 (:instance s03-a-reached-pre-head-sampled-write-uses-the-numbered-address-and-its-observer-bank
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-reached-sampled-scalar-retirement-value-fits-its-exact-signed-lane
                            (bank (car row)))
                 s03-the-reached-sampled-ordinary-retirement-value-fits-its-exact-signed-lane
                 (:instance s03-an-actual-scalar-retirement-bank-reports-only-the-selected-reference-write
                            (bank (car row)) (value (nth 3 (acl2::s03-sampled-decoded-transaction
                                                           (acl2::stories260k-fixed-rom) sampled))))
                 (:instance s03-an-actual-ordinary-retirement-bank-reports-only-the-selected-reference-write
                            (bank (car row)) (value (nth 3 (acl2::s03-sampled-decoded-transaction
                                                           (acl2::stories260k-fixed-rom) sampled))))
                 (:instance s03-local-retirement-rows-leave-cache-banks-to-the-physical-plane-observer
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-expected-local-retirement-lane acl2::s03-numbered-site-index-environment
                                          car-cons cdr-cons (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-fitted-local-retirement-rows-match-the-sampled-reference-destination-and-value
  (b* ((rom (acl2::stories260k-fixed-rom))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (dst (nth 2 transaction))
       (value (nth 3 transaction))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (equal (s03-head-contact "result" pre) (loghead 64 value)))
      (equal (s260-local-bank-rows *s14-model-banks* t observed-pre observed-post)
             (s03-expected-local-retirement-lane (car dst) dst value))))
  :hints (("Goal"
           :use ((:instance s03-a-reached-pre-head-sampled-write-uses-the-numbered-address-and-its-observer-bank
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-exact-local-retirement-lanes-produce-one-row-for-a-listed-local-destination
                            (banks *s14-model-banks*)
                            (dst (nth 2 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (value (nth 3 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-all-local-retirement-lanes-match-p
                                          s03-each-fitted-local-retirement-lane-is-the-sampled-reference-write-at-that-bank
                                          (:e no-duplicatesp-equal) (:e strip-cars) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
