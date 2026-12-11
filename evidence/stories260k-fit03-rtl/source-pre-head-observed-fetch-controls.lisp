(in-package "SV")
(include-book "source-pre-head-execution-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-fetch-observer-reads-the-unshadowed-pc-issue-and-store-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "pc" observed-pre) (s03-head-contact "pc" pre))
         (equal (s260-core-pin "issue" observed-pre) (s03-head-contact "issue" pre))
         (equal (s260-core-pin "store" observed-pre) (s03-head-contact "store" pre))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin s03-head-contact
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) mv-nth car-cons cdr-cons (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-fetch-issue-contact-and-idle-engine-successors-produce-no-launches
  (implies (and (equal (s260-core-pin "issue" pre) 0)
                (equal (s260-pin '("core" "divider" . "busy_q") post) 0)
                (equal (s260-pin '("core" "root" . "busy_q") post) 0))
    (equal (s260-issued-computation pre post) nil))
  :hints (("Goal"
           :in-theory (union-theories '(s260-issued-computation s260-engine-launch
                                        (:e equal) (:e not) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-released-direct-fetch-observer-names-the-actual-pc-and-does-not-issue-or-store
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s260-core-pin "pc" observed-pre) pc)
           (equal (s260-core-pin "issue" observed-pre) 0)
           (equal (s260-core-pin "store" observed-pre) 0)
           (implies (and (equal (s260-pin '("core" "divider" . "busy_q") observed-post) 0)
                         (equal (s260-pin '("core" "root" . "busy_q") observed-post) 0))
             (equal (s260-issued-computation observed-pre observed-post) nil)))))
  :hints (("Goal"
           :use ((:instance s03-the-fetch-observer-reads-the-unshadowed-pc-issue-and-store-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                            (age 0) (common (s260-source-configuration)))
                 (:instance s03-the-fetch-issue-contact-and-idle-engine-successors-produce-no-launches
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (union-theories '((:e equal) (:e member-equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
