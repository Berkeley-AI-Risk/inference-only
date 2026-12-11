(in-package "SV")
(include-book "reference-sampled-cdf-commit"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "source-sampler-cdf-done"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-tape-write-record"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-reference-terminal-sampler-event-list
  (b* ((prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled))
       (owner (acl2::tp-get :owner sampled))
       (rng (acl2::tp-get :rng sampled))
       (crosses (acl2::ts-cdf-cross-p prefix mass target))
       (token (if crosses 511 selected)))
    (implies (and (equal (acl2::tp-get :phase sampled) :cross)
                  (equal (acl2::tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (natp selected))
      (equal (mv-nth 1 (acl2::ts-sample-clock rom sampled))
             (list (list :cdf-cross owner 511 prefix mass target (+ prefix mass) crosses)
                   (list :sample-commit owner rng token (acl2::ts-advance rng))
                   (list :write owner (list :tape (len (acl2::tp-get :tape sampled))) token)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-reference-cdf-clock-at-the-last-row-commits-the-token-and-advances-the-generator
                            (acl2::sampled sampled) (acl2::rom rom)))
           :in-theory (union-theories '(mv-nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-cdf-sampler-record-and-tape-row-emit-three-ordered-effects
  (implies (and (equal (car effects) crossing)
                (equal (cdr effects) (list (list :sample-commit owner rng token next-rng)))
                (equal tape-row (list (list :tape (list :tape length) token))))
    (equal (append effects (s260-effect-rows :write owner tape-row))
           (list crossing (list :sample-commit owner rng token next-rng)
                 (list :write owner (list :tape length) token))))
  :hints (("Goal"
           :cases ((consp effects))
           :in-theory (union-theories '(s260-effect-rows binary-append car-cons cdr-cons default-cdr endp (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-terminal-physical-sampler-and-tape-effects-match-the-reference-commit
  (b* (((mv & pre post) (s03-work-edge env))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled))
       (owner (acl2::tp-get :owner sampled))
       (rng (acl2::tp-get :rng sampled))
       (length (len (acl2::tp-get :tape sampled)))
       (crosses (acl2::ts-cdf-cross-p prefix mass target))
       (token (if crosses 511 selected))
       (sampling (s03-observed-sampler-phase-effects pre post owner)))
    (implies (and (equal (acl2::tp-get :phase sampled) :cross)
                  (equal (acl2::tp-get :row sampled) 511)
                  (natp prefix) (integerp mass) (natp target) (unsigned-byte-p 9 selected)
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s03-sampler-effect-word "phase" 4 nil pre) 9)
                  (equal (s260-pin "done" pre) 1) (equal (s260-pin "winner" pre) token)
                  (equal (s260-pin "length" pre) length) (unsigned-byte-p 8 length)
                  (equal (s03-sampler-effect-rng pre) rng)
                  (equal (s03-sampler-effect-rng post) (acl2::ts-advance rng))
                  (equal (car sampling) (list :cdf-cross owner 511 prefix mass target (+ prefix mass) crosses)))
      (equal (append sampling (s260-effect-rows :write owner (s260-tape-row t pre post)))
             (mv-nth 1 (acl2::ts-sample-clock rom sampled)))))
  :hints (("Goal"
           :use (s03-reference-terminal-sampler-event-list
                 (:instance s03-the-actual-tape-write-record-on-done-has-the-current-length-and-winner
                            (length (len (acl2::tp-get :tape sampled)))
                            (token (s260-pin "winner" (mv-nth 1 (s03-work-edge env)))))
                 (:instance s03-cdf-phase-effects-after-the-crossing-record-the-terminal-sampled-token-and-generator
                            (pre (mv-nth 1 (s03-work-edge env))) (post (mv-nth 2 (s03-work-edge env)))
                            (owner (acl2::tp-get :owner sampled)))
                 (:instance s03-cdf-sampler-record-and-tape-row-emit-three-ordered-effects
                            (effects (s03-observed-sampler-phase-effects (mv-nth 1 (s03-work-edge env))
                                       (mv-nth 2 (s03-work-edge env)) (acl2::tp-get :owner sampled)))
                            (crossing (car (s03-observed-sampler-phase-effects (mv-nth 1 (s03-work-edge env))
                                             (mv-nth 2 (s03-work-edge env)) (acl2::tp-get :owner sampled))))
                            (tape-row (s260-tape-row t (mv-nth 1 (s03-work-edge env)) (mv-nth 2 (s03-work-edge env))))
                            (owner (acl2::tp-get :owner sampled)) (rng (acl2::tp-get :rng sampled))
                            (token (s260-pin "winner" (mv-nth 1 (s03-work-edge env))))
                            (length (len (acl2::tp-get :tape sampled)))
                            (next-rng (acl2::ts-advance (acl2::tp-get :rng sampled)))))
           :in-theory (union-theories '(bitp (:e unsigned-byte-p) (:e equal) (:e zp)
                                        (:type-prescription len)
                                        unsigned-byte-p integer-range-p natp (:e expt))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
