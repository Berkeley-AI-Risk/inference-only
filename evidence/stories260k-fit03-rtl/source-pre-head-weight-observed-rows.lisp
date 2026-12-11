(in-package "SV")
(include-book "source-sampled-core-observer-probes"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-trained-weight-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/sv/svex/env-ops" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-weight-observer-reads-the-physical-clock-enable-address-and-result
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (words (s03-measured-paths *s03-weight-read-physical-paths* pre)))
    (and (equal (s260-core-pin "weight_read" observed-pre) (car words))
         (equal (s260-core-pin "weight_addr" observed-pre) (cadr words))
         (equal (s260-core-pin "weight_q" observed-post)
                (car (s03-measured-paths '(("core" . "weight_q")) post)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-core-effect-probe-pair s260-core-pin s260-pin
                                        s03-measured-paths svex-env-lookup-of-append svex-env-boundp-of-svex-alist-eval
                                        (:e svex-lookup) (:e svar) (:e endp) mv-nth (:e zp) car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-weight-observer-decodes-the-signed-ten-bit-reference-coefficient
  (implies (signed-byte-p 10 coefficient)
    (equal (s260-pin-word (loghead 10 coefficient) 10 t) coefficient))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-zero-ext 4vec-concat
                              4vec-rsh 4vec-shift-core 4vec 4vec->upper 4vec->lower 2vec-p 2vec->val
                              bitops::cancel-loghead-under-logext acl2::logext-identity acl2::loghead-identity)
           :do-not-induct t))))

(local (defthmd s03-the-first-rom-row-is-the-enabled-observed-weight
  (implies (equal (s260-core-pin "weight_read" pre) 1)
    (equal (car (s260-rom-rows pre post))
           (list :weights
                 (s260-address-from-pins :weights (s260-core-pin "weight_addr" pre))
                 (s260-pin-word (s260-core-pin "weight_q" post) 10 t))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane binary-append
                                        car-cons cdr-cons endp (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-reassembling-the-trained-table-key-keeps-the-declared-address
  (let ((key (s03-pre-head-trained-weight-key pc lane column ell token)))
    (implies (member-equal pc '(1 6 11 15 19 54 63 68 72 85 94))
      (equal (list :rom (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)) key)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-pre-head-trained-weight-key member-equal nth car-cons cdr-cons
                                        (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-first-observed-rom-row-is-the-trained-word-for-the-measured-weight-fetch
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (key (s03-pre-head-trained-weight-key pc lane column ell token))
       (coefficient (acl2::tp-read key ram rom tape)))
    (implies (and (member-equal pc '(1 6 11 15 19 54 63 68 72 85 94))
                  (unsigned-byte-p 10 lane) (unsigned-byte-p 10 column) (unsigned-byte-p 3 ell)
                  (implies (equal pc 94) (equal ell 0))
                  (equal (s03-head-contact "pc" pre) pc)
                  (equal (s03-pre-head-address-bindings pre)
                         (pairlis$ *s260-address-variables* (list pc lane column k ell pos token arg0)))
                  (equal (car (s03-measured-paths *s03-weight-read-physical-paths* pre)) 1)
                  (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))
      (equal (car (s260-rom-rows observed-pre observed-post))
             (list :weights key coefficient))))
  :hints (("Goal"
           :use (stories260k-fit03-a-measured-pre-head-weight-fetch-delivers-the-reference-word-at-the-selected-coordinate
                 s03-reassembling-the-trained-table-key-keeps-the-declared-address
                 (:instance s03-the-weight-observer-reads-the-physical-clock-enable-address-and-result
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-a-trained-weight-coordinate-round-trips-through-its-physical-address
                            (bank (cadr (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (ell (nth 2 (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (row (nth 3 (s03-pre-head-trained-weight-key pc lane column ell token)))
                            (col (nth 4 (s03-pre-head-trained-weight-key pc lane column ell token))))
                 (:instance s03-the-weight-observer-decodes-the-signed-ten-bit-reference-coefficient
                            (coefficient (acl2::tp-read
                                           (s03-pre-head-trained-weight-key pc lane column ell token)
                                           ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-trained-work-edge s03-the-first-rom-row-is-the-enabled-observed-weight
                                          car-cons cdr-cons cons-equal (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
