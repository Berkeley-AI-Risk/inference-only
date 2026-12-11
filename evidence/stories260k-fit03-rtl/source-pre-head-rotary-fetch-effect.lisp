(in-package "SV")
(include-book "source-pre-head-rotary-active-control"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-observed-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-configured-rotary-read"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-rotary-port-list-starts-with-the-clock-input-evaluations
  (let ((ports (svexlist-eval *s03-rotary-port-low-equations* env))
        (clock-inputs (svexlist-eval *s03-rotary-clock-input-equations* env)))
    (and (equal (car ports) (car clock-inputs))
         (equal (cadr ports) (cadr clock-inputs))))
  :hints (("Goal"
           :in-theory (union-theories '(svexlist-eval-of-cons car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-measured-rotary-bypass-path-is-the-monitor-cosine-contact
  (equal (s03-measured-paths *s03-rotary-clock-output-paths* sample)
         (list (s260-pin *s03-observed-rotary-cos-path* sample)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-measured-paths s260-pin (:e endp) (:e svar))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-released-rotary-fetch-uses-the-reached-key-and-reports-its-exact-signed-word
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (key (s03-rotary-reference-key pc i pos))
       (word (acl2::tp-read key ram (acl2::stories260k-fixed-rom) tape)))
    (implies (and (s03-rotary-site-operand pc) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0))
      (and (signed-byte-p 16 word)
           (equal (s260-pin *s03-observed-rotary-cos-path* post) (loghead 16 word))
           (equal (s260-rom-rows observed-pre observed-post)
                  (append
                   (s260-observed-lane
                    (s260-core-pin "weight_read" observed-pre) :weights
                    (s260-address-from-pins :weights (s260-core-pin "weight_addr" observed-pre))
                    (s260-pin-word (s260-core-pin "weight_q" observed-post) 10 t))
                   (list (list :rotary key word))
                   (s260-observed-lane
                    (s260-pin '("core" "exponential" . "request_valid_i") observed-pre) :exp
                    (s260-address-from-pins :exp (s260-pin '("core" "exponential" . "index_i") observed-pre))
                    (s260-pin-word (s260-pin '("core" "exponential" . "value_o") observed-post) 31 nil)))))))
  :hints (("Goal"
           :use ((:instance s03-a-released-rotary-clock-uses-the-reached-tensor-address-and-holds-after-fetch
                            (age 0) (common (s260-source-configuration)))
                 (:instance s03-the-rotary-port-list-starts-with-the-clock-input-evaluations
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 (:instance stories260k-fit03-the-actual-configured-rotary-port-loads-the-signed-reference-word-or-holds
                            (enable 1) (address (s03-rotary-word-address pc i pos)) (pins pin)
                            (old (s03-head-contact "cos_q"
                                    (mv-nth 1 (s03-work-edge
                                               (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                 (:instance s03-the-measured-rotary-bypass-path-is-the-monitor-cosine-contact
                            (sample (mv-nth 2 (s03-work-edge
                                               (s03-source-edge-environment prior pin (s260-source-configuration))))))
                 (:instance s03-the-ordered-rom-observer-records-the-exact-signed-rotary-fetch-between-weight-and-exponential-rows
                            (env (s03-source-edge-environment prior pin (s260-source-configuration)))
                            (enable 1) (address (s03-rotary-word-address pc i pos))
                            (word (acl2::tp-read (s03-rotary-reference-key pc i pos) ram
                                                (acl2::stories260k-fixed-rom) tape))))
           :in-theory (union-theories '(s03-head-contact 4vec-p-of-svex-env-lookup car-cons cdr-cons
                                        (:e svar) (:e equal) (:e bitp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
