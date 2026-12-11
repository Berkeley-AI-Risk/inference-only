(in-package "SV")
(include-book "source-sampled-step-launch-command"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(local (defthmd s03-the-physical-parent-start-wire-is-the-compiled-child-launch-port
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (equal (s03-measured-paths '(("core" . "start")) pre)
           (s03-measured-paths '("start") pre)))
  :hints (("Goal"
           :use ((:instance s03-core-probe-miters-denote
                            (xs (s03-work-low-equations '(("core" . "start"))))
                            (ys (s03-work-low-equations '("start"))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes
                            (paths '(("core" . "start"))))
                 (:instance s03-work-low-equations-denote-the-expanded-pre-probes (paths '("start"))))
           :in-theory (union-theories '((:e s03-core-probe-miters-pass-p)
                                        (:e s03-known-measured-paths-p) (:e s03-work-low-equations))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-an-accepted-core-launch-has-the-service-start-pin-high
  (b* (((mv & pre &) (s03-work-edge env)))
    (implies (s03-idle-core-accepts-the-measured-launch-p pre)
      (equal (s260-pin "start" pre) 1)))
  :hints (("Goal"
           :use s03-the-physical-parent-start-wire-is-the-compiled-child-launch-port
           :in-theory (union-theories '(s03-idle-core-accepts-the-measured-launch-p
                                        s03-measured-paths s260-pin cons-equal
                                        (:e s260-child-paths) (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
