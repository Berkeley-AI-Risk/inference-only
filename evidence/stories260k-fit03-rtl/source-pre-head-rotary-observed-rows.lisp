(in-package "SV")
(include-book "source-pre-head-rotary-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-read-observation"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-rotary-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "centaur/sv/svex/alist-thms" :dir :system))

(defthmd s03-the-ordered-observer-uses-the-first-two-compiled-rotary-low-equations
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre &) (s03-core-effect-probe-pair env pre post))
       (values (svexlist-eval *s03-rotary-port-low-equations* env)))
    (and (equal (s260-pin '("core" "rotary_rom" . "CE") observed-pre) (car values))
         (equal (s260-pin '("core" "rotary_rom" . "AD") observed-pre) (cadr values))))
  :hints (("Goal"
           :use (s03-the-low-rotary-equations-observe-the-actual-source-ports
                 (:instance svex-alist-eval-of-append
                            (a *s03-extra-core-effect-probe-equations*) (b *s03-work-probe-equations*)
                            (env (acons "clk" 0 env))))
           :in-theory (union-theories '(s03-work-edge s03-core-effect-probe-pair s03-measured-paths
                                        s260-pin car-cons cdr-cons
                                        mv-nth (:e append) (:e zp) (:e endp) (:e svar))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-aligned-rotary-observer-address-drops-the-four-padding-bits
  (implies (unsigned-byte-p 10 address)
    (and (natp (ash address 4)) (equal (logtail 4 (ash address 4)) address)))
  :hints (("Goal"
           :in-theory (e/d (bitops::logtail-of-ash unsigned-byte-p integer-range-p)
                           (ash logtail))
           :do-not-induct t))))

(defthmd s03-the-ordered-rom-observer-records-the-exact-signed-rotary-fetch-between-weight-and-exponential-rows
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (values (svexlist-eval *s03-rotary-port-low-equations* env)))
    (implies (and (bitp enable) (unsigned-byte-p 10 address)
                  (equal (car values) enable) (equal (cadr values) (ash address 4))
                  (implies (equal enable 1)
                    (and (signed-byte-p 16 word)
                         (equal (s260-pin *s03-observed-rotary-cos-path* post) (loghead 16 word)))))
      (equal (s260-rom-rows observed-pre observed-post)
             (append
              (s260-observed-lane
                (s260-core-pin "weight_read" observed-pre) :weights
                (s260-address-from-pins :weights (s260-core-pin "weight_addr" observed-pre))
                (s260-pin-word (s260-core-pin "weight_q" observed-post) 10 t))
              (if (equal enable 1) (list (list :rotary (s260-address-from-pins :rotary address) word)) nil)
              (s260-observed-lane
                (s260-pin '("core" "exponential" . "request_valid_i") observed-pre) :exp
                (s260-address-from-pins :exp (s260-pin '("core" "exponential" . "index_i") observed-pre))
                (s260-pin-word (s260-pin '("core" "exponential" . "value_o") observed-post) 31 nil))))))
  :hints (("Goal"
           :cases ((equal enable 1))
           :use (s03-the-aligned-rotary-observer-address-drops-the-four-padding-bits
                 s03-the-ordered-observer-uses-the-first-two-compiled-rotary-low-equations
                 s03-the-physical-rotary-read-event-observes-the-same-signed-word-as-the-bypass)
           :in-theory (union-theories '(s260-rom-rows s260-observed-lane bitp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
