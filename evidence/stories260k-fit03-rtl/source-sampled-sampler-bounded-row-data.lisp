(in-package "SV")
(include-book "source-sampled-sampler-row-data"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-bank-bounds"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-the-bounded-reference-bank-gives-the-required-value-bounds-on-either-read-pin
  (b* ((row (acl2::tp-get :row sampled))
       (phase (acl2::tp-get :phase sampled))
       (next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (word (acl2::tp-get :row-data next)))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (member-equal phase '(:read-score :read-mass))
                  (unsigned-byte-p 9 row) (acl2::s03-reference-sampler-bank-bounds-p sampled))
      (if (equal phase :read-score)
          (and (signed-byte-p 40 word) (<= word (acl2::tp-get :maximum sampled)))
        (and (natp word) (<= word #x40000000) (unsigned-byte-p 31 word) (equal (loghead 40 word) word)))))
  :hints (("Goal"
           :use (s03-either-reference-sampler-read-pin-latches-the-current-reference-row
                 (:instance acl2::s03-reference-sampler-bank-bounds-p-necc
                            (acl2::sampled sampled) (acl2::probe (acl2::tp-get :row sampled))))
           :in-theory (e/d (acl2::s03-reference-sampler-logit-address-p
                            acl2::loghead-identity unsigned-byte-p integer-range-p nfix natp)
                           (loghead acl2::ts-row acl2::tp-get acl2::ts-cycle mv-nth
                            acl2::s03-reference-sampler-bank-bounds-p
                            acl2::s03-reference-sampler-bank-bounds-p-necc))
           :do-not-induct t)))
