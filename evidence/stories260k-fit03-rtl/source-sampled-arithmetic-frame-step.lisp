(in-package "SV")
(include-book "source-sampled-pre-head-hold-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-the-threaded-arithmetic-edge-is-the-work-clock-with-its-reference-and-serializer-successors
  (b* (((list prior edge ghost sampled greedy shadow dirty tx-cursor) frame)
       (rom (acl2::stories260k-fixed-rom))
       ((mv next pre &) (s03-trained-work-edge prior pin))
       ((mv & & next-ghost) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv next-sampled & &) (acl2::ts-cycle pin edge rom sampled))
       ((mv next-greedy & &) (acl2::tp-engine rom greedy))
       (cache (acl2::m5d-cache-shadow-step rom greedy shadow dirty))
       (next-cursor (s14-uart-ghost-next (s03-saved-transmitter prior) tx-cursor
                                        (s03-reference-transmit-word (s03-transmit-command pre)))))
    (equal (s03-sampled-hold-frame-step pin frame)
           (list next (1+ (nfix edge)) next-ghost next-sampled next-greedy (car cache) (cadr cache) next-cursor)))
  :hints (("Goal"
           :use ((:instance s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                            (prior (car frame)) (pins pin) (edge (cadr frame)) (ghost (caddr frame))))
           :in-theory (union-theories '(s03-sampled-hold-frame-step car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-one-matching-arithmetic-record-is-agreement-on-that-single-physical-pin
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((mv & record &) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv reference events commit) (acl2::ts-cycle pin edge rom sampled)))
    (iff (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost rom sampled)
           (s03-sampled-clock-record-agrees-p rom record reference events commit)))
  :hints (("Goal"
           :in-theory (union-theories '(s03-source-and-reference-clocks-agree-p car-cons cdr-cons endp)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
