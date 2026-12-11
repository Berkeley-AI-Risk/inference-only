(in-package "SV")
(include-book "source-pre-head-exponential-read-effect"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-exponential-request"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-operand"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-exponential-rom-index-decodes-from-the-signed-source-word
  (implies (signed-byte-p 64 word)
    (equal (s03-exp-index-of-signed-word (loghead 64 word)) (max 0 (min 4096 word))))
  :hints (("Goal"
           :in-theory (enable s03-exp-index-of-signed-word bitops::cancel-loghead-under-logext
                              acl2::logext-identity)))))

(local (defthmd s03-a-single-exponential-operand-has-one-indexed-reference-read-after-fetch
  (b* ((rom (acl2::stories260k-fixed-rom))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (args (cadr tx))
       (index (max 0 (min 4096 (cadar args))))
       (key (list :rom :exp 0 0 index))
       (value (acl2::tp-read key (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled))))
    (implies (and (equal (caar decoded) :lut) (equal (cddar decoded) '((:a))))
      (equal (acl2::tp-reads (last args) owner) (list (list :read owner key value)))))
  :hints (("Goal"
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::tp-transaction acl2::tp-args
                                        acl2::tp-reads last car-cons cdr-cons binary-append endp
                                        (:e consp) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-a-nonempty-rom-suffix-determines-the-last-read
  (implies (consp suffix)
    (equal (last (append prefix suffix)) (last suffix)))
  :hints (("Goal" :induct (len prefix) :in-theory (enable last)))))

(local (defthmd s03-an-enabled-configured-exponential-read-is-the-final-observed-rom-read
  (b* ((rom (acl2::stories260k-fixed-rom))
       (env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (operand (s03-head-contact "arg0" pre))
       (index (s03-exp-index-of-signed-word operand))
       (key (list :rom :exp 0 0 index))
       (value (acl2::tp-read key ram rom tape)))
    (implies (and (equal (car (s03-physical-exp-input-values env)) 1)
                  (unsigned-byte-p 64 operand)
                  (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0))
      (equal (s260-effect-rows :read owner (last (s260-rom-rows observed-pre observed-post)))
             (list (list :read owner key value)))))
  :hints (("Goal"
           :use ((:instance s03-a-configured-enabled-exponential-read-loads-the-reference-word-for-the-actual-clamped-index
                            (pins pin))
                 (:instance s03-the-ordered-rom-observer-records-the-exact-exponential-request-after-weight-and-rotary-rows
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))
                            (enable 1)
                            (index (s03-exp-index-of-signed-word
                                      (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                        (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (word (acl2::tp-read
                                    (list :rom :exp 0 0 (s03-exp-index-of-signed-word
                                      (s03-head-contact "arg0" (mv-nth 1 (s03-work-edge
                                        (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                                    ram (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(s03-a-nonempty-rom-suffix-determines-the-last-read s260-effect-rows last
                                        bitp acl2::consp-of-append car-cons cdr-cons endp
                                        (:e equal) (:e endp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-released-exponential-clock-observes-the-indexed-read-of-the-sampled-transaction
  (b* ((common (s260-source-configuration))
       (rom (acl2::stories260k-fixed-rom))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       (request-env (s03-source-edge-environment fetched request-pin common))
       ((mv & request response) (s03-work-edge request-env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair request-env request response))
       (entry (list 1 0 pc 0 i j k ell pos limit))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (member-equal pc '(48 76))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (s14-progress-domain entry) (equal (s03-pre-head-saved-cursor prior) entry)
                  (consp (acl2::tp-get :plan sampled))
                  (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
                  (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car request-pin) 1) (equal (s03-head-contact "cancel" request) 0))
      (equal (s260-effect-rows :read owner (last (s260-rom-rows observed-pre observed-post)))
             (acl2::tp-reads (last (cadr tx)) owner))))
  :hints (("Goal"
           :use ((:instance s03-the-sampled-exponential-sites-use-the-single-named-accumulator-operand (age 0))
                 s03-a-single-exponential-operand-has-one-indexed-reference-read-after-fetch
                 s03-the-released-exponential-request-clock-carries-the-original-sampled-argument
                 (:instance s03-the-exponential-rom-index-decodes-from-the-signed-source-word
                            (word (cadar (cadr (acl2::s03-sampled-decoded-transaction (acl2::stories260k-fixed-rom) sampled)))))
                 (:instance stories260k-fit03-released-pre-head-clocks-request-the-exponential-lut-only-at-the-two-age-one-sites
                            (age 1) (pin request-pin) (common (s260-source-configuration))
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                           prior fetch-pin (s260-source-configuration))))))
                 (:instance s03-an-enabled-configured-exponential-read-is-the-final-observed-rom-read
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))
                            (pin request-pin)
                            (prior (mv-nth 0 (s03-work-edge (s03-source-edge-environment
                                                           prior fetch-pin (s260-source-configuration)))))))
           :in-theory (set-difference-theories
                        (union-theories '(s03-sampled-pre-head-memory-matches-p member-equal (:e equal))
                                        (theory 'minimal-theory))
                        '(mv-nth))
           :do-not '(preprocess)
           :do-not-induct t)))
