(in-package "SV")
(include-book "source-core-full-phase-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-compiled-service-transition-keys-are-the-only-captured-bindings
  (iff (svex-env-boundp key (svex-alist-eval transition env))
       (member-equal (svar-fix key) (svarlist-fix (svex-alist-keys transition))))
  :hints (("Goal" :in-theory (enable svex-env-boundp-of-svex-alist-eval svex-alist-keys
                                     svex-lookup svarlist-fix svar-fix)))))

(local (defthmd s03-core-config-inventory-is-in-both-configurations-and-outside-all-pin-and-delay-bindings
  (let ((common *s03-common-config-keys*)
        (greedy (s260-path-keys *s260-fixed-input-paths*)))
    (and (equal (svarlist-fix common) common)
         (subsetp-equal common (svarlist-fix greedy))
         (member-equal (make-svar :name '("core" . "weight_rom")) common)
         (not (intersectp-equal common (cons *s03-sampler-rom-key* '("clk" "rst_n" "uart_rx"))))
         (not (intersectp-equal common (svarlist-fix (svex-alist-keys (s03-closed-core-transition t)))))
         (not (intersectp-equal common (svarlist-fix (svex-alist-keys (s03-closed-core-transition nil)))))))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-closed-core-transition) (:e s260-path-keys) (:e svex-alist-keys)
                                        (:e svarlist-fix) (:e subsetp-equal) (:e intersectp-equal) (:e member-equal) (:e svar))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-key-from-the-common-configuration-is-present-in-an-extraction
  (implies (member-equal (svar-fix key) (svarlist-fix keys))
    (and (svex-env-boundp key (svex-env-extract keys config))
         (equal (svex-env-lookup key (svex-env-extract keys config)) (svex-env-lookup key config))))
  :hints (("Goal" :in-theory (enable svex-env-boundp-of-svex-env-extract svex-env-lookup-of-svex-env-extract)))))

(local (defthmd s03-one-common-configuration-word-survives-both-actual-physical-clock-phases
  (implies (member-equal (svar-fix key) *s03-common-config-keys*)
    (and (equal (svex-env-lookup key (s03-sampled-core-clock-environment nil s pins common)) (svex-env-lookup key common))
         (equal (svex-env-lookup key (s03-sampled-core-clock-environment t s pins common)) (svex-env-lookup key common))
         (equal (svex-env-lookup key (s03-greedy-core-clock-environment nil g pins common)) (svex-env-lookup key common))
         (equal (svex-env-lookup key (s03-greedy-core-clock-environment t g pins common)) (svex-env-lookup key common))))
  :hints (("Goal"
           :use (s03-core-config-inventory-is-in-both-configurations-and-outside-all-pin-and-delay-bindings
                 (:instance s03-a-key-from-the-common-configuration-is-present-in-an-extraction
                            (keys *s03-common-config-keys*) (config common))
                 (:instance s03-a-key-from-the-common-configuration-is-present-in-an-extraction
                            (keys (s260-path-keys *s260-fixed-input-paths*)) (config common)))
           :in-theory (union-theories '(s03-sampled-core-clock-environment s03-greedy-core-clock-environment
                                        s03-engine-rising-env s03-source-edge-environment s260-driving-env s03-source-config
                                        s03-closed-core-transition s03-compiled-service-transition-keys-are-the-only-captured-bindings
                                        svex-env-lookup-of-append svex-env-lookup-of-cons-split svex-env-boundp-of-append
                                        svex-env-lookup-of-svex-env-extract svex-env-boundp-of-svex-env-extract
                                        acl2::subsetp-member acl2::intersectp-member acons binary-append
                                        car-cons cdr-cons (:e member-equal) (:e svar-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-extracting-the-agreeing-configuration-keys-returns-the-same-list
  (implies (svex-envs-agree keys a b)
    (equal (svex-env-extract keys a) (svex-env-extract keys b)))
  :hints (("Goal" :induct (svex-envs-agree keys a b)
           :in-theory (enable svex-envs-agree svex-env-extract)))))

(defthm stories260k-fit03-both-actual-service-clock-phases-inherit-every-shared-configuration-word
  (let ((senv (s03-sampled-core-clock-environment high s pins common))
        (genv (s03-greedy-core-clock-environment high g pins common))
        (weight (make-svar :name '("core" . "weight_rom"))))
    (and (equal (svex-env-extract *s03-common-config-keys* senv) (svex-env-extract *s03-common-config-keys* common))
         (equal (svex-env-extract *s03-common-config-keys* genv) (svex-env-extract *s03-common-config-keys* common))
         (equal (svex-env-lookup weight senv) (svex-env-lookup weight common))
         (equal (svex-env-lookup weight genv) (svex-env-lookup weight common))))
  :hints (("Goal"
           :cases ((not high))
           :use ((:instance s03-one-common-configuration-word-survives-both-actual-physical-clock-phases
                            (key (make-svar :name '("core" . "weight_rom"))))
                 (:instance s03-one-common-configuration-word-survives-both-actual-physical-clock-phases
                            (key (svex-envs-disagree-witness *s03-common-config-keys*
                                   (s03-sampled-core-clock-environment high s pins common) common)))
                 (:instance s03-one-common-configuration-word-survives-both-actual-physical-clock-phases
                            (key (svex-envs-disagree-witness *s03-common-config-keys*
                                   (s03-greedy-core-clock-environment high g pins common) common)))
                 (:instance s03-extracting-the-agreeing-configuration-keys-returns-the-same-list
                            (keys *s03-common-config-keys*)
                            (a (s03-sampled-core-clock-environment high s pins common)) (b common))
                 (:instance s03-extracting-the-agreeing-configuration-keys-returns-the-same-list
                            (keys *s03-common-config-keys*)
                            (a (s03-greedy-core-clock-environment high g pins common)) (b common)))
           :in-theory (union-theories '(svex-envs-agree-by-witness
                                        s03-sampled-core-clock-environment s03-greedy-core-clock-environment
                                        (:e svar-fix) (:e svar) (:e member-equal) (:e svarlist-fix))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
