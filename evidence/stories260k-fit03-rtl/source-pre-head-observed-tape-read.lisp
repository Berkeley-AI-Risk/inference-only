(in-package "SV")
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-unsigned"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defconst *s03-tape-read-observation-inputs* '(("tape_ram" . "CEB") ("tape_ram" . "ADB")))
(defconst *s03-tape-read-observation-output* '(("tape_ram" . "DO")))

(local (defthmd s03-the-opening-tape-address-is-padded-from-the-measured-core-position
  (s03-pre-probe-cut-p '("position") '(("core" . "tape_addr")) '(("tape_ram" . "ADB"))
                        '((concat 3 0 (concat 7 "position" 0))))
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-the-opening-tape-bus-and-core-input-use-the-same-nine-data-bits
  (s03-four-state-list-equal-p
   (s03-work-high-equations *s03-saved-tape-fetch-paths*)
   (list (svex-call 'partsel (list 0 9 (car (s03-work-high-equations *s03-tape-read-observation-output*))))))
  :hints (("Goal" :in-theory (union-theories '((:e s03-four-state-list-equal-p) (:e s03-work-high-equations)
                                             (:e svex-call))
                                           (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-opening-tape-read-contacts-stay-visible-in-the-observer
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-pin '("tape_ram" . "CEB") observed-pre)
                (s260-pin '("tape_ram" . "CEB") pre))
         (equal (s260-pin '("tape_ram" . "ADB") observed-pre)
                (s260-pin '("tape_ram" . "ADB") pre))
         (equal (s260-pin '("tape_ram" . "DO") observed-post)
                (s260-pin '("tape_ram" . "DO") post))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-pin mv-nth car-cons cdr-cons
                                        svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-opening-tape-observer-decodes-the-measured-read-fields
  (implies (and (unsigned-byte-p 7 position) (unsigned-byte-p 9 token)
                (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
                (equal (s260-pin '("tape_ram" . "ADB") pre) (ash position 3))
                (equal (4vec-part-select 0 9 (s260-pin '("tape_ram" . "DO") post)) token))
    (equal (s260-tape-row nil pre post) (list (list :tape (list :tape position) token))))
  :hints (("Goal"
           :in-theory (e/d (s260-tape-row s260-observed-lane s260-address-from-pins
                            s260-pin-word bitops::logtail-of-ash unsigned-byte-p integer-range-p)
                           (s260-pin logtail ash 4vec-part-select))
           :do-not-induct t))))

(local (defthmd s03-the-live-opening-tape-mux-addresses-the-physical-position
  (s03-pre-probe-cut-p *s03-core-tape-fetch-inputs* *s03-core-tape-fetch-input-paths*
                        *s03-core-tape-fetch-output-paths* *s03-core-tape-fetch-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-the-open-tape-location-and-fetch-enable-are-decoded-on-the-entry-clock
  (implies (unsigned-byte-p 7 position)
    (equal (svexlist-eval *s03-core-tape-fetch-equations*
                         (pairlis$ *s03-core-tape-fetch-inputs* (list 1 0 0 position)))
           (list 1 position)))
  :rule-classes nil))

(local (defthmd s03-the-tape-observer-address-encodes-the-seven-bit-position
  (implies (unsigned-byte-p 7 position)
    (equal (svexlist-eval '((concat 3 0 (concat 7 "position" 0)))
                         (list (cons "position" position)))
           (list (ash position 3))))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-apply 4vec-concat 4vec
                            4vec->upper 4vec->lower 2vec-p 2vec->val
                            svex-env-lookup-of-cons-split 4vec-fix acl2::loghead-identity)
                           (unsigned-byte-p integer-range-p loghead ash))
           :do-not-induct t))))

(defthmd s03-the-tape-observer-measures-the-enabled-and-padded-actual-open-read
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (implies (and (unsigned-byte-p 7 position)
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 0 position)))
      (and (equal (s260-pin '("tape_ram" . "CEB") observed-pre) 1)
           (equal (s260-pin '("tape_ram" . "ADB") observed-pre) (ash position 3)))))
  :hints (("Goal"
           :use (s03-the-live-opening-tape-mux-addresses-the-physical-position
                 s03-the-opening-tape-address-is-padded-from-the-measured-core-position
                 s03-the-open-tape-location-and-fetch-enable-are-decoded-on-the-entry-clock
                 s03-the-tape-observer-address-encodes-the-seven-bit-position
                 s03-the-measured-opening-tape-read-contacts-stay-visible-in-the-observer
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-tape-fetch-inputs*) (inputs *s03-core-tape-fetch-input-paths*)
                            (outputs *s03-core-tape-fetch-output-paths*) (expressions *s03-core-tape-fetch-equations*))
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals '("position")) (inputs '(("core" . "tape_addr")))
                            (outputs '(("tape_ram" . "ADB")))
                            (expressions '((concat 3 0 (concat 7 "position" 0))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-measured-paths s260-pin pairlis$ car-cons cdr-cons cons-equal
                                          (:e svar) (:e endp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))

(local (defthmd s03-the-tape-output-has-a-post-clock-equation
  (consp (s03-work-high-equations *s03-tape-read-observation-output*))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-work-high-equations) (:e consp) (:e equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-first-of-the-evaluated-tape-equations-is-its-evaluated-head
  (implies (consp equations)
    (equal (svex-eval (car equations) env) (car (svexlist-eval equations env))))
  :hints (("Goal"
           :expand ((svexlist-eval equations env))
           :in-theory (union-theories '(endp car-cons (:e equal)) (theory 'minimal-theory))))))

(local (defthmd s03-the-nine-bit-tape-expression-evaluates-to-the-concrete-output-slice
  (equal (svexlist-eval (list (svex-call 'partsel (list 0 9 raw))) env)
         (list (4vec-part-select 0 9 (svex-eval raw env))))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons svexlist-eval-nil svex-eval-of-svex-call
                                        svex-apply 4veclist-nth-safe 4veclist-fix nth
                                        return-type-of-svex-eval.val 4vec-fix-of-4vec svex-eval-of-quoted
                                        (:e svex-kind) (:e svex-quote->val) (:e fnsym-fix) (:e 4vec-fix)
                                        (:e zp) (:e binary-+)
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-nine-observed-tape-data-bits-equal-the-next-saved-core-input
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       ((mv & observed-post) (s03-core-effect-probe-pair env pre post)))
    (equal (4vec-part-select 0 9 (s260-pin '("tape_ram" . "DO") observed-post))
           (s03-saved-tape-fetch next)))
  :hints (("Goal"
           :use (s03-the-opening-tape-bus-and-core-input-use-the-same-nine-data-bits
                 s03-the-tape-output-has-a-post-clock-equation
                 (:instance s03-the-first-of-the-evaluated-tape-equations-is-its-evaluated-head
                            (equations (s03-work-high-equations *s03-tape-read-observation-output*))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-four-state-list-equal-denotes
                            (xs (s03-work-high-equations *s03-saved-tape-fetch-paths*))
                            (ys (list (svex-call 'partsel (list 0 9
                                        (car (s03-work-high-equations *s03-tape-read-observation-output*))))))
                            (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-tape-read-observation-output*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-work-high-equations-denote-the-expanded-post-probes
                            (paths *s03-saved-tape-fetch-paths*) (env (s03-source-edge-environment prior pins common)))
                 (:instance s03-a-checked-contact-projection-reads-prior-and-next-saved-state
                            (paths *s03-saved-tape-fetch-paths*))
                 (:instance s03-the-measured-opening-tape-read-contacts-stay-visible-in-the-observer
                            (env (s03-source-edge-environment prior pins common))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-saved-tape-fetch s03-measured-paths s260-pin
                                          svexlist-eval-of-cons svexlist-eval-nil
                                          s03-the-nine-bit-tape-expression-evaluates-to-the-concrete-output-slice
                                          (:e s03-known-measured-paths-p) (:e s03-contact-saved-state-check-p)
                                          (:e svar) (:e endp) (:e equal) car-cons cdr-cons cons-equal)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-open-tape-observer-reports-the-actual-position-and-logical-token-from-the-source-memory
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (ports (s03-measured-tape-primitive-inputs pre))
       (write (svex-env-lookup "we" ports))
       (slot (svex-env-lookup "slot" ports))
       (token (nth position tape)))
    (implies (and (bitp (car pins)) (bitp (cadr pins))
                  (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 0 position))
                  (bitp write) (implies (equal write 1) (unsigned-byte-p 8 slot))
                  (unsigned-byte-p 7 position) (< position (len tape)) (unsigned-byte-p 9 token)
                  (s03-saved-tape-matches-logical-tape-p tape prior))
      (equal (s260-tape-row nil observed-pre observed-post)
             (list (list :tape (list :tape position) token)))))
  :hints (("Goal"
           :use (stories260k-fit03-the-live-pc-zero-intake-clock-fetches-the-current-position-from-the-physical-tape
                 (:instance s03-the-tape-observer-measures-the-enabled-and-padded-actual-open-read
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-nine-observed-tape-data-bits-equal-the-next-saved-core-input
                            (common (s260-source-configuration))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-the-opening-tape-observer-decodes-the-measured-read-fields
                                          (:e equal) car-cons cdr-cons)
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
