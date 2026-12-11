(in-package "SV")
(include-book "source-sampled-pre-head-cache-half-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-local-retirement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-released-retirement-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-reference-retire-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defund s03-expected-cache-retirement-half-row (bank half dst value)
  (if (and (equal bank (car dst)) (equal half (acl2::logbit 14 (s14-flat-address dst))))
      (list (list bank dst value)) nil)))

(local (defthmd s03-union-of-the-local-branch-and-the-four-cache-halves-is-the-single-transaction-write
  (equal (append (s03-expected-local-retirement-lane (car dst) dst value)
                 (s03-expected-cache-retirement-half-row :kc 0 dst value)
                 (s03-expected-cache-retirement-half-row :kc 1 dst value)
                 (s03-expected-cache-retirement-half-row :vc 0 dst value)
                 (s03-expected-cache-retirement-half-row :vc 1 dst value))
         (list (list (car dst) dst value)))
  :hints (("Goal"
           :cases ((equal (car dst) :kc) (equal (car dst) :vc) (equal (acl2::logbit 14 (s14-flat-address dst)) 0))
           :in-theory (e/d (s03-expected-local-retirement-lane s03-expected-cache-retirement-half-row
                            binary-append member-equal acl2::logbit bitp)
                           (s14-flat-address logbitp))
           :do-not-induct t))))

(defthmd s03-all-measured-pre-head-core-write-rows-are-the-single-sampled-retirement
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
      (equal (s03-measured-core-write-rows observed-pre observed-post)
             (list (list (car dst) dst value)))))
  :hints (("Goal"
           :use (s03-the-fitted-local-retirement-rows-match-the-sampled-reference-destination-and-value
                 (:instance s03-union-of-the-local-branch-and-the-four-cache-halves-is-the-single-transaction-write
                            (dst (nth 2 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (value (nth 3 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))
                 (:instance s03-a-released-cache-retirement-half-reports-only-its-selected-sampled-reference-write
                            (bank :kc) (half 0))
                 (:instance s03-a-released-cache-retirement-half-reports-only-its-selected-sampled-reference-write
                            (bank :kc) (half 1))
                 (:instance s03-a-released-cache-retirement-half-reports-only-its-selected-sampled-reference-write
                            (bank :vc) (half 0))
                 (:instance s03-a-released-cache-retirement-half-reports-only-its-selected-sampled-reference-write
                            (bank :vc) (half 1)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-measured-core-write-rows s03-expected-cache-retirement-half-row
                                          (:e member-equal) (:e bitp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-a-selected-physical-row-reports-one-reference-write-event
  (let ((rows (s03-measured-core-write-rows pre post)) (tape (s260-tape-row t pre post)))
    (implies (and (equal record (list next (s260-effect-rows :write owner rows) nil tape))
                  (equal rows (list (list bank dst value)))
                  (not (equal bank :unobserved-enable)))
      (equal (mv-nth 1 record) (list (list :write owner dst value)))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-effect-rows mv-nth car-cons cdr-cons
                                        (:e endp) (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-released-pre-head-retirement-clock-matches-the-sampled-write-effect
  (b* ((rom (acl2::stories260k-fixed-rom))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled))
       (owner (acl2::tp-get :owner sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv next pre &) (s03-work-edge env)))
    (implies (and (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (natp pc) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))
                  (equal (s03-head-contact "result" pre) (loghead 64 (nth 3 transaction)))
                  (s03-typed-idle-engine-p :root (s03-iterative-engine-saved :root next))
                  (s03-typed-idle-engine-p :divider (s03-iterative-engine-saved :divider next)))
      (equal (mv-nth 1 (s03-observed-core-edge prior pin owner earlier-reads))
             (mv-nth 1 (acl2::ts-core-clock rom sampled)))))
  :hints (("Goal"
           :use (s03-all-measured-pre-head-core-write-rows-are-the-single-sampled-retirement
                 (:instance s03-a-reached-pre-head-sampled-write-uses-the-numbered-address-and-its-observer-bank
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-released-retirement-with-typed-idle-successors-reports-only-physical-core-writes
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-the-aligned-sampled-pre-head-retirement-reports-the-exact-reference-write
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-selected-physical-row-reports-one-reference-write-event
                            (owner (acl2::tp-get :owner sampled))
                            (record (s03-observed-core-edge prior pin (acl2::tp-get :owner sampled) earlier-reads))
                            (next (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                   (s03-source-edge-environment prior pin (s260-source-configuration))
                                   (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                   (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (dst (nth 2 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (value (nth 3 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))
                            (bank (car (nth 2 (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p
                                          (:e member-equal) (:e strip-cars) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
