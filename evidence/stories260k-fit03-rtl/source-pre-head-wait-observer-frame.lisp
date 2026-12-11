(in-package "SV")
(include-book "source-pre-head-wait-work-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-quiet-core-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(include-book "source-trained-weight-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "std/lists/repeat" :dir :system))

(local (defthmd s03-work-pins-outside-the-observer-overlay-keep-their-values
  (implies (not (intersectp-equal (s03-output-keys paths) (svex-alist-keys equations)))
    (equal (s03-measured-paths paths (append (svex-alist-eval equations env) pre))
           (s03-measured-paths paths pre)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-output-keys s03-measured-paths intersectp-equal
                            svex-env-boundp-of-svex-alist-eval svex-env-lookup-of-append svex-lookup
                            acl2::alist-keys-member-hons-assoc-equal)
                           (svex-env-lookup svex-alist-eval svex-alist-keys svex-env-boundp))))))

(local (defthmd s03-the-wait-enable-contacts-are-outside-the-added-observer-equations
  (not (intersectp-equal (s03-output-keys *s03-wait-ordinary-enable-paths*)
                         (svex-alist-keys *s03-extra-core-effect-probe-equations*)))
  :hints (("Goal"
           :in-theory (union-theories '((:e intersectp-equal) (:e s03-output-keys) (:e svex-alist-keys))
                                      (theory 'minimal-theory))))))

(defthmd s03-the-core-observer-sees-no-ordinary-work-enable-on-an-age-one-clock
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s03-measured-paths '(("core" . "age")) pre) '(1))
      (s03-all-observed-pins-zero-p *s03-wait-ordinary-enable-paths* observed-pre)))
  :hints (("Goal"
           :use (s03-the-wait-enable-contacts-are-outside-the-added-observer-equations
                 s03-the-measured-age-one-clock-keeps-every-ordinary-work-enable-low
                 (:instance s03-work-pins-outside-the-observer-overlay-keep-their-values
                            (paths *s03-wait-ordinary-enable-paths*)
                            (equations *s03-extra-core-effect-probe-equations*)
                            (env (acons "clk" 0 env)) (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-zero-observed-pins-are-exactly-the-zero-vector
                            (paths *s03-wait-ordinary-enable-paths*)
                            (sample (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (union-theories '(s03-core-effect-probe-pair mv-nth car-cons (:e zp) (:e len) (:e repeat))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-ordered-weight-enable-uses-an-existing-work-probe
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (equal (s260-core-pin "weight_read" observed-pre)
           (car (s03-measured-paths *s03-weight-read-physical-paths* pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin
                                        s03-measured-paths svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) (:e endp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-pre-head-wait-clock-observes-a-weight-read-only-for-embedding
  (b* ((env (s03-source-edge-environment prior pin common))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 1 i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-core-pin "weight_read" observed-pre) (if (equal pc 1) 1 0))))
  :hints (("Goal"
           :use ((:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit (age 1))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc 1 i j k ell pos limit)))
                 (:instance s03-the-ordered-weight-enable-uses-an-existing-work-probe
                            (env (s03-source-edge-environment prior pin common)))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (age 1) (live 1) (env (s03-source-edge-environment prior pin common))))
           :in-theory (set-difference-theories
                        (union-theories '(len true-listp nth car-cons cdr-cons bitp member-equal
                                          (:e unsigned-byte-p) (:e equal) (:e zp) (:e binary-+) (:e <))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
