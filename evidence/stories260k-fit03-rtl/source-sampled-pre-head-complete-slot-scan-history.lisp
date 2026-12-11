(in-package "SV")
(include-book "source-sampled-pre-head-complete-slot-scan"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-related-hold-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(defthmd s03-scanning-complete-released-slots-reconstructs-the-actual-history-and-frame
  (b* (((mv used rest final-frame &) (s03-scan-complete-released-pre-head-slots pins frame marks target)))
    (and (true-listp used)
         (equal (append used rest) pins)
         (equal final-frame (s03-sampled-hold-frame-after-pins used frame))))
  :hints (("Goal"
           :induct (s03-scan-complete-released-pre-head-slots pins frame marks target)
           :expand ((:free (initial) (s03-sampled-hold-frame-after-pins nil initial)))
           :in-theory (union-theories '(s03-scan-complete-released-pre-head-slots
                                        acl2::associativity-of-append acl2::true-listp-of-append
                                        car-cons cdr-cons endp mv-nth binary-append
                                        s03-the-threaded-arithmetic-frame-composes-over-consecutive-physical-pins
                                        (:e equal))
                                      (theory 'minimal-theory)))
          ("Subgoal *1/1"
           :use ((:instance acl2::s03-the-released-slot-split-reconstructs-the-original-pins-at-the-exact-boundary
                            (acl2::count (s03-saved-pre-head-slot-length (car frame)))
                            (acl2::pins pins) (acl2::edge (cadr frame))
                            (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::s (cadddr frame)))))))
