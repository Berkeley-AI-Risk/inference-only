(in-package "SV")
(include-book "source-pre-head-address-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-tied-weight-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(defconst *s03-embedding-fetch-locals* '("pc" "age" "live"))
(defconst *s03-embedding-fetch-inputs* (s260-child-paths '("core") *s03-embedding-fetch-locals*))
(local (defconst *s03-embedding-weight-enable* '(("core" . "weight_read"))))
(local (defconst *s03-embedding-weight-enable-expressions*
  (s260-source-control-expressions '("weight_read") (list (cons "live" "live")))))

(local (defthmd s03-the-compiled-embedding-fetch-enable-is-the-measured-source-contact
  (s03-pre-probe-cut-p *s03-embedding-fetch-locals* *s03-embedding-fetch-inputs*
                       *s03-embedding-weight-enable* *s03-embedding-weight-enable-expressions*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-a-live-embedding-reads-the-weight-rom-at-age-one
  (implies (and (unsigned-byte-p 7 age) (bitp live))
    (equal (svexlist-eval *s03-embedding-weight-enable-expressions*
                         (pairlis$ *s03-embedding-fetch-locals* (list 1 age live)))
           (list (if (and (equal age 1) (equal live 1)) 1 0))))
  :rule-classes nil))

(local (fgl::def-fgl-thm s03-the-checked-pc-one-address-expression-selects-the-exact-embedding-coordinate
  (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane))
    (equal (car (svexlist-eval (s03-pre-head-reference-address-words 1)
                              (pairlis$ *s260-address-variables* (list 1 lane j k ell pos token arg0))))
           (+ (* 64 token) lane)))
  :rule-classes nil))

(local (defthmd s03-the-measured-embedding-address-uses-the-active-lane-and-token-operand
  (implies (equal (s03-head-contact "pc" pre) 1)
    (equal (s03-pre-head-address-bindings pre)
           (pairlis$ *s260-address-variables*
                     (list 1 (s03-head-contact "ii" pre) (s03-head-contact "jj" pre)
                           (s03-head-contact "kk" pre) (s03-head-contact "ell" pre)
                           (s03-head-contact "pos" pre) (s03-head-contact "token_operand" pre)
                           (s03-head-contact "arg0" pre)))))
  :hints (("Goal"
           :in-theory (e/d (s03-pre-head-address-bindings (:e s260-address-input-paths)
                            s03-measured-paths s03-head-contact) (svex-env-lookup))))))

(defthmd s03-on-a-live-pc-one-edge-the-measured-weight-ports-use-the-latched-token-and-lane
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (and (unsigned-byte-p 7 age) (bitp live) (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths *s03-embedding-fetch-inputs* pre) (list 1 age live))
                  (equal (s03-head-contact "ii" pre) lane)
                  (equal (s03-head-contact "token_operand" pre) token))
      (equal (s03-measured-paths *s03-weight-read-physical-paths* pre)
             (list (if (and (equal age 1) (equal live 1)) 1 0) (+ (* 64 token) lane)
                   (s03-head-contact "weight_q" pre)))))
  :hints (("Goal"
           :use (s03-the-compiled-embedding-fetch-enable-is-the-measured-source-contact
                 s03-a-live-embedding-reads-the-weight-rom-at-age-one
                 stories260k-fit03-the-pre-head-weight-tape-and-scratch-addresses-implement-the-checked-reference-table
                 (:instance s03-the-measured-embedding-address-uses-the-active-lane-and-token-operand
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-checked-pc-one-address-expression-selects-the-exact-embedding-coordinate
                            (j (s03-head-contact "jj" (mv-nth 1 (s03-work-edge env))))
                            (k (s03-head-contact "kk" (mv-nth 1 (s03-work-edge env))))
                            (ell (s03-head-contact "ell" (mv-nth 1 (s03-work-edge env))))
                            (pos (s03-head-contact "pos" (mv-nth 1 (s03-work-edge env))))
                            (arg0 (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-embedding-fetch-locals*) (inputs *s03-embedding-fetch-inputs*)
                            (outputs *s03-embedding-weight-enable*) (expressions *s03-embedding-weight-enable-expressions*)))
           :in-theory (set-difference-theories
                        (union-theories '(s03-head-contact s03-measured-paths (:e s03-pre-head-measured-address-paths)
                                          (:e svar) (:e natp) (:e <) (:e equal) car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not-induct t)))

(defthm stories260k-fit03-the-actual-embedding-weight-read-latches-the-trained-token-row-and-activation-lane
  (b* (((mv & pre post) (s03-trained-work-edge prior pins)))
    (implies (and (unsigned-byte-p 9 token) (unsigned-byte-p 6 lane)
                  (equal (s03-measured-paths '(("core" . "pc") ("core" . "age") ("core" . "live")) pre)
                         '(1 1 1))
                  (equal (s03-head-contact "ii" pre) lane)
                  (equal (s03-head-contact "token_operand" pre) token))
      (equal (s03-head-contact "weight_q" post)
             (loghead 10 (acl2::tp-read (list :rom :emb 0 token lane) ram (acl2::stories260k-fixed-rom) tape)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-configured-weight-port-clocks-the-trained-coefficient-from-every-legal-address
                 (:instance stories260k-fit03-every-trained-tied-weight-image-word-matches-its-vocabulary-row-and-activation-column
                            (row token) (col lane))
                 (:instance s03-on-a-live-pc-one-edge-the-measured-weight-ports-use-the-latched-token-and-lane
                            (age 1) (live 1) (env (s03-source-edge-environment prior pins (s260-source-configuration)))))
           :in-theory (union-theories '(s03-trained-work-edge s03-measured-paths s03-head-contact unsigned-byte-p
                                        integer-range-p natp (:e expt) (:e svar) (:e <) (:e equal) (:e bitp)
                                        car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
