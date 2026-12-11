(in-package "SV")
(include-book "source-sampled-interruption-to-reusable"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-observer-state-composition"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reference-packet-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/list-fix" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

; A continuation may be receiving a command or sending the previous reply.
(defund s03-sampled-continuation-ready-p (source owner reference cursor rom)
  (and (s03-reusable-sampled-parked-state-p source owner reference cursor rom)
       (s03-settings-byte-list-p (acl2::tp-get :partial reference))
       (implies (acl2::tp-get :tx reference)
         (s03-reusable-sampled-reply-p source owner reference cursor rom))))

; A matched prefix either consumes all of this history or leaves a state
; from which the service can resume checking the remaining binary pins.
(defund s03-sampled-service-prefix-p (pins used rest source edge owner reference cursor rom)
  (b* (((list next at next-owner after)
        (s03-source-and-reference-state-after-clocks used source edge owner rom reference)))
    (and (true-listp used) (equal (append used rest) pins)
         (acl2::tp-pins-p rest)
         (s03-source-and-reference-clocks-agree-p used source edge owner rom reference)
         (implies (consp rest)
           (and (natp at) (s03-sampled-continuation-ready-p next next-owner after cursor rom))))))

(defthmd s03-a-reusable-sampled-reply-is-ready-to-resume-at-a-binary-history-boundary
  (implies (s03-reusable-sampled-reply-p source owner reference cursor rom)
    (s03-sampled-continuation-ready-p source owner reference cursor rom))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reusable-sampled-reply-p s03-sampled-continuation-ready-p
                                        (:e s03-settings-byte-list-p))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-adding-a-matching-physical-clock-prefix-preserves-the-exact-service-continuation
  (b* (((list next at next-owner after)
        (s03-source-and-reference-state-after-clocks prefix source edge owner rom reference)))
    (implies (and (true-listp prefix) (equal (append prefix middle) pins)
                  (s03-source-and-reference-clocks-agree-p prefix source edge owner rom reference)
                  (s03-sampled-service-prefix-p middle used rest next at next-owner after cursor rom))
      (s03-sampled-service-prefix-p pins (append prefix used) rest source edge owner reference cursor rom)))
  :hints (("Goal"
           :use ((:instance s03-source-and-reference-clock-agreement-composes-across-an-exact-pin-prefix
                            (suffix used) (ghost owner))
                 (:instance s03-the-observer-state-from-consecutive-pin-histories-is-the-composed-successor
                            (prior source) (ghost owner) (suffix used)))
           :in-theory (union-theories '(s03-sampled-service-prefix-p acl2::associativity-of-append
                                        acl2::true-listp-of-append)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-an-exhausted-service-prefix-proves-agreement-for-the-entire-history
  (implies (s03-sampled-service-prefix-p pins used nil source edge owner reference cursor rom)
    (s03-source-and-reference-clocks-agree-p pins source edge owner rom reference))
  :hints (("Goal"
           :in-theory (union-theories '(s03-sampled-service-prefix-p acl2::append-of-nil acl2::list-fix-when-true-listp)
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-a-binary-asserted-reset-restarts-at-an-actual-ready-service-boundary
  (b* (((mv source & owner) (s03-observe-sampled-source-edge prior pin edge ghost))
       ((mv after & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (and (acl2::tp-pins-p (list pin)) (equal (car pin) 0))
      (and (s03-source-and-reference-clocks-agree-p (list pin) prior edge ghost rom reference)
           (s03-sampled-continuation-ready-p source owner after nil rom))))
  :hints (("Goal"
           :use stories260k-fit03-a-binary-asserted-reset-matches-and-restores-the-reusable-parked-state
           :in-theory (union-theories '(s03-sampled-continuation-ready-p acl2::ts-cycle mv-nth car-cons cdr-cons
                                        (:e acl2::ts-reset) (:e acl2::tp-get) (:e s03-settings-byte-list-p)
                                        (:e eql) (:e equal) (:e binary-+) (:e zp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-a-single-observed-clock-delivers-the-source-reference-owner-and-edge-at-its-exact-successor
  (b* (((mv after & next-owner) (s03-observe-sampled-source-edge source pin edge owner))
       ((mv next-ref & &) (acl2::ts-cycle pin edge rom reference)))
    (implies (natp edge)
      (equal (s03-source-and-reference-state-after-clocks (list pin) source edge owner rom reference)
             (list after (1+ edge) next-owner next-ref))))
  :hints (("Goal"
           :expand ((s03-source-and-reference-state-after-clocks (list pin) source edge owner rom reference)
                    (:free (next at next-owner after)
                      (s03-source-and-reference-state-after-clocks nil next at next-owner rom after)))
           :in-theory (union-theories '(nfix natp car-cons cdr-cons (:e endp)) (theory 'minimal-theory))
           :do-not-induct t)))
