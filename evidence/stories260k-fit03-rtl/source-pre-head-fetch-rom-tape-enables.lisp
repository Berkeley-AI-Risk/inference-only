(in-package "SV")
(include-book "source-pre-head-rotary-observed-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-rotary-argument"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-observer-links"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-measured-fetch-coordinate"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-tape-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-core-observer-rom-weight-and-tape-enables-use-the-measured-source-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post)))
    (and (equal (s260-core-pin "weight_read" observed-pre)
                (car (s03-measured-paths *s03-weight-read-physical-paths* pre)))
         (equal (s260-pin '("tape_ram" . "CEB") observed-pre)
                (car (s03-measured-paths *s03-core-tape-fetch-output-paths* pre)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin
                                        s03-measured-paths svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) (:e endp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-reached-fetch-exposes-the-position-lane-and-live-control-for-the-rom-and-tape
  (implies (and (equal (s03-measured-paths *s03-pre-head-saved-cursor-paths* pre)
                       (list 1 0 pc 0 i j k ell pos limit))
                (equal (s03-measured-paths *s03-normalization-scalar-fetch-inputs* pre) (list pc 0 1)))
    (and (equal (s03-measured-paths *s03-rotary-control-input-paths* pre) (list pc 0 1 i pos))
         (equal (s03-measured-paths *s03-rotary-decode-input-paths* pre)
                (list pc 0 1 i pos (s03-head-contact "rotary_data" pre)))
         (equal (s03-measured-paths *s03-core-tape-fetch-input-paths* pre) (list 1 0 pc pos))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s03-head-contact cons-equal car-cons cdr-cons
                                        (:e svar) (:e endp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reached-rom-and-tape-fetch-coordinates-fit-the-physical-inputs
  (implies (s14-progress-domain (list 1 0 pc 0 i j k ell pos limit))
    (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (unsigned-byte-p 10 i)
         (integer-listp (list pc 0 1 i pos))))
  :hints (("Goal"
           :expand ((s14-progress-domain (list 1 0 pc 0 i j k ell pos limit)))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p integer-listp nth
                                        car-cons cdr-cons eql (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (fgl::def-fgl-thm s03-the-compiled-age-zero-tape-read-selects-only-the-open-copy-site
  (implies (and (unsigned-byte-p 8 pc) (unsigned-byte-p 7 pos) (< pc 98))
    (equal (car (svexlist-eval *s03-core-tape-fetch-equations*
                               (pairlis$ *s03-core-tape-fetch-inputs* (list 1 0 pc pos))))
           (if (equal pc 0) 1 0)))
  :rule-classes nil))

(local (defund s03-rotary-enable-at-fetch-pc (pc)
  (svex-eval (car *s03-rotary-port-expressions*)
             (list (cons "pc" pc) '("age" . 0) '("live" . 1)))))

(local (defun s03-rotary-enable-table-checked-p (count)
  (if (zp count) t
    (and (equal (s03-rotary-enable-at-fetch-pc (1- count))
                (if (s03-rotary-site-operand (1- count)) 1 0))
         (s03-rotary-enable-table-checked-p (1- count))))))

(local (defthmd s03-the-rotary-enable-table-is-checked-at-every-eight-bit-pc
  (s03-rotary-enable-table-checked-p 256)
  :hints (("Goal" :in-theory (union-theories '((:e s03-rotary-enable-table-checked-p))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-rotary-enable-table-covers-its-numbered-entry
  (implies (and (natp pc) (< pc (nfix count)) (s03-rotary-enable-table-checked-p count))
    (equal (s03-rotary-enable-at-fetch-pc pc) (if (s03-rotary-site-operand pc) 1 0)))
  :hints (("Goal" :induct (s03-rotary-enable-table-checked-p count)
           :in-theory (e/d (s03-rotary-enable-table-checked-p)
                           (s03-rotary-enable-at-fetch-pc s03-rotary-site-operand))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-the-compiled-fetch-enable-has-no-rotary-address-or-data-dependencies
  (subsetp-equal (svex-vars (car *s03-rotary-port-expressions*)) (svarlist-fix '("pc" "age" "live")))
  :hints (("Goal" :in-theory (union-theories '((:e svex-vars) (:e subsetp-equal) (:e svarlist-fix))
                                            (theory 'minimal-theory))))))

(local (defthmd s03-the-rotary-enable-environment-uses-only-the-physical-control-words
  (implies (integerp pc)
    (equal (svex-env-extract '("pc" "age" "live")
                              (pairlis$ *s03-rotary-decode-inputs* (list pc 0 1 i pos data)))
           (list (cons "pc" pc) '("age" . 0) '("live" . 1))))
  :hints (("Goal"
           :in-theory (union-theories '(svex-env-extract svex-env-fastlookup svex-env-lookup-of-cons-split
                                        4vec-fix-of-4vec 4vec-p-when-integerp pairlis$ car-cons cdr-cons
                                        (:e svar-fix) (:e equal) (:e endp) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-compiled-age-zero-rotary-read-selects-exactly-the-rotary-sites
  (implies (unsigned-byte-p 8 pc)
    (equal (car (svexlist-eval *s03-rotary-port-expressions*
                               (pairlis$ *s03-rotary-decode-inputs* (list pc 0 1 i pos data))))
           (if (s03-rotary-site-operand pc) 1 0)))
  :hints (("Goal"
           :use (s03-the-rotary-enable-table-is-checked-at-every-eight-bit-pc
                 (:instance s03-the-checked-rotary-enable-table-covers-its-numbered-entry (count 256))
                 s03-the-compiled-fetch-enable-has-no-rotary-address-or-data-dependencies
                 s03-the-rotary-enable-environment-uses-only-the-physical-control-words
                 (:instance svex-eval-extract-var-superset (x (car *s03-rotary-port-expressions*))
                            (vars '("pc" "age" "live"))
                            (env (pairlis$ *s03-rotary-decode-inputs* (list pc 0 1 i pos data)))))
           :in-theory (union-theories '(svexlist-eval-of-cons car-cons s03-rotary-enable-at-fetch-pc
                                        unsigned-byte-p integer-range-p natp (:e nfix) (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-tape-fetch-cut-is-the-exact-measured-ram-enable
  (s03-pre-probe-cut-p *s03-core-tape-fetch-inputs* *s03-core-tape-fetch-input-paths*
                        *s03-core-tape-fetch-output-paths* *s03-core-tape-fetch-equations*)
  :hints (("Goal" :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(defthmd s03-the-released-age-zero-rom-and-tape-observer-enables-select-only-the-direct-read-sites
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (< pc 98) (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal (s260-core-pin "weight_read" observed-pre)
                  (if (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) 1 0))
           (equal (s260-pin '("core" "rotary_rom" . "CE") observed-pre)
                  (if (s03-rotary-site-operand pc) 1 0))
           (equal (s260-pin '("core" "exponential" . "request_valid_i") observed-pre) 0)
           (equal (s260-pin '("tape_ram" . "CEB") observed-pre) (if (equal pc 0) 1 0)))))
  :hints (("Goal"
           :use (s03-the-reached-rom-and-tape-fetch-coordinates-fit-the-physical-inputs
                 (:instance s03-the-full-core-cursor-ports-read-the-saved-state-before-and-after-the-edge
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-released-pre-head-fetch-uses-the-actual-saved-address-coordinates-and-live-bit
                            (age 0) (common (s260-source-configuration)))
                 (:instance s03-a-reached-fetch-exposes-the-position-lane-and-live-control-for-the-rom-and-tape
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-core-observer-rom-weight-and-tape-enables-use-the-measured-source-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-measured-pre-head-weight-port-is-enabled-only-at-the-actual-trained-fetch-sites
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))) (age 0) (live 1))
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (age 0) (common (s260-source-configuration)))
                 (:instance s03-the-ordered-exponential-observer-reads-the-measured-request-and-index
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-ordered-observer-uses-the-first-two-compiled-rotary-low-equations
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-low-rotary-equations-observe-the-actual-source-ports
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-actual-rotary-enable-address-and-bypass-decode-follow-the-measured-core
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance s03-the-compiled-age-zero-rotary-read-selects-exactly-the-rotary-sites
                            (data (s03-head-contact "rotary_data"
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 s03-the-compiled-age-zero-tape-read-selects-only-the-open-copy-site
                 s03-the-tape-fetch-cut-is-the-exact-measured-ram-enable
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-core-tape-fetch-inputs*) (inputs *s03-core-tape-fetch-input-paths*)
                            (outputs *s03-core-tape-fetch-output-paths*) (expressions *s03-core-tape-fetch-equations*)
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))))
           :in-theory (set-difference-theories
                        (union-theories '(car-cons cdr-cons (:e unsigned-byte-p) (:e bitp) (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
