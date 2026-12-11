(in-package "SV")
(include-book "source-pre-head-special-read-lookup"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-observed-tape-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-rom/native-rom" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-numbered-opening-transaction-reads-the-logical-tape-position
  (implies (and (natp pos) (integerp (nth pos tape)))
    (equal (car (cadr (acl2::tp-transaction
                        (list (nth 0 *s14-pc-insns*) (acl2::s03-numbered-site-index-environment 0 0 0 0 pos))
                        ram rom tape)))
           (list (list :tape pos) (nth pos tape))))
  :hints (("Goal"
           :in-theory (e/d (acl2::s03-numbered-site-index-environment acl2::tp-transaction
                            acl2::tp-args acl2::tp-address acl2::tp-indices acl2::tp-index
                            acl2::tp-get acl2::tp-read acl2::tp-value)
                           (nth floor mod))
           :do-not-induct t))))

(defthmd s03-the-numbered-sampled-tape-fetch-role-reports-its-measured-reference-token
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 0 0 0 0 0 0 pos limit))
       (tape (acl2::tp-get :tape sampled))
       (token (nth pos tape))
       (ports (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" ports))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (roles (cadr (nth 0 *s260-mux-roles*))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled))
                  (bitp (car pins)) (bitp (cadr pins))
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 0 pos))
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 (svex-env-lookup "slot" ports)))
                  (unsigned-byte-p 7 pos) (< pos (len tape)) (unsigned-byte-p 9 token)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (s03-role-reports-its-reference-argument-p (car roles) (car args)
        (s260-source-access-rows nil observed-pre observed-post))))
  :hints (("Goal"
           :use ((:instance s03-the-numbered-opening-transaction-reads-the-logical-tape-position
                            (ram (acl2::tp-get :ram sampled)) (rom (acl2::stories260k-fixed-rom))
                            (tape (acl2::tp-get :tape sampled)))
                 (:instance stories260k-fit03-a-live-sampled-pre-head-instruction-computes-the-numbered-site-transaction
                            (pc 0) (age 0) (i 0) (j 0) (k 0) (ell 0) (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-open-tape-observer-reports-the-actual-position-and-logical-token-from-the-source-memory
                            (position pos) (tape (acl2::tp-get :tape sampled)))
                 (:instance s03-the-tape-observer-measures-the-enabled-and-padded-actual-open-read
                            (position pos) (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-role-reports-its-reference-argument-p
                                          s03-the-full-physical-read-observer-finds-the-tape-role-in-the-measured-tape-row
                                          natp unsigned-byte-p integer-range-p car-cons cdr-cons cons-equal
                                          (:e nth) (:e car) (:e cdr) (:e consp) (:e equal) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
