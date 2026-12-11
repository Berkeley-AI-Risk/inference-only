(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix-boundaries"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
  (equal (s03-sampled-hold-frame-after-pins (append prefix suffix) frame)
         (s03-sampled-hold-frame-after-pins suffix
           (s03-sampled-hold-frame-after-pins prefix frame)))
  :hints (("Goal"
           :induct (s03-sampled-hold-frame-after-pins prefix frame)
           :in-theory (union-theories
                        '(s03-sampled-hold-frame-after-pins binary-append endp car-cons cdr-cons
                          (:induction s03-sampled-hold-frame-after-pins))
                        (theory 'minimal-theory)))))

(defthmd s03-agreement-for-consecutive-arithmetic-pins-composes-at-the-threaded-frame
  (b* (((list prior edge ghost sampled) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((list next next-edge next-ghost next-sampled)
        (s03-sampled-hold-frame-after-pins prefix frame)))
    (equal (s03-source-and-reference-clocks-agree-p (append prefix suffix) prior edge ghost rom sampled)
           (and (s03-source-and-reference-clocks-agree-p prefix prior edge ghost rom sampled)
                (s03-source-and-reference-clocks-agree-p suffix next next-edge next-ghost rom next-sampled))))
  :hints (("Goal"
           :use ((:instance s03-the-terminal-hold-frame-projects-the-exact-source-and-reference-prefix
                            (pins prefix))
                 (:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                            (source (car frame)) (edge (cadr frame)) (ghost (caddr frame))
                            (reference (cadddr frame)) (rom (acl2::stories260k-fixed-rom))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
