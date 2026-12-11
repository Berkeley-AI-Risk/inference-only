(in-package "SV")
(include-book "source-sampled-reusable-parked-decoder"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-append-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/len" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-the-fit03-vocabulary-is-closed-under-appending-one-token
  (implies (and (acl2::m5dp-token-list-p tape) (unsigned-byte-p 9 token))
    (acl2::m5dp-token-list-p (append tape (list token))))
  :hints (("Goal" :induct (acl2::m5dp-token-list-p tape)
           :in-theory (enable acl2::m5dp-token-list-p append)))))

(local (defthmd s03-a-normalized-cache-counter-is-natural
  (natp (nfix cached))
  :hints (("Goal" :in-theory (enable natp nfix)))))

(local (defthmd s03-appending-one-token-does-not-change-an-already-cached-tape-prefix
  (implies (and (natp cached) (<= cached (len tape)))
    (equal (take cached (append tape (list token))) (take cached tape)))
  :hints (("Goal"
           :use ((:instance acl2::take-of-append (n cached) (x tape) (y (list token))))
           :in-theory (e/d (acl2::take-of-len-free acl2::take-of-zero)
                           (take acl2::take-of-append))
           :do-not-induct t))))

(local (defthmd s03-appending-one-token-makes-a-positive-length-and-an-uncached-suffix-in-range
  (implies (and (natp cached) (<= cached (len tape)) (< (len tape) 128))
    (let ((extended (append tape (list token))))
      (and (consp extended) (true-listp extended)
           (<= (len extended) 129) (<= cached 128) (< cached (len extended)))))
  :hints (("Goal" :in-theory (disable binary-append) :do-not-induct t))))

(defthmd s03-a-legal-reference-append-retains-the-cached-prefix-and-grows-a-valid-uncached-suffix
  (b* ((after (mv-nth 0 (acl2::ts-cycle pins edge rom reference)))
       (tape (acl2::tp-get :tape reference))
       (token (acl2::s03-sampled-reference-append-token reference)))
    (implies (and (equal (car pins) 1) token (< (len tape) 128)
                  (not (acl2::tp-get :tx reference)) (not (acl2::tp-get :plan reference))
                  (not (acl2::tp-get :phase reference))
                  (acl2::m5d-idle-numerical-p reference rom)
                  (acl2::m5dp-token-list-p tape))
      (and (acl2::m5d-idle-numerical-p after rom)
           (acl2::s03-sampled-tape-capacity-p after)
           (acl2::s03-sampled-tape-has-an-uncached-suffix-p after)
           (acl2::m5dp-token-list-p (acl2::tp-get :tape after))
           (true-listp (acl2::tp-get :tape after)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-a-legal-reference-append-changes-the-tape-and-reply-without-changing-the-cache-or-generator
                            (acl2::sampled reference) (acl2::pins pins) (acl2::edge edge) (acl2::rom rom))
                 (:instance s03-the-fit03-vocabulary-is-closed-under-appending-one-token
                            (tape (acl2::tp-get :tape reference)) (token (acl2::s03-sampled-reference-append-token reference)))
                 (:instance s03-appending-one-token-does-not-change-an-already-cached-tape-prefix
                            (tape (acl2::tp-get :tape reference)) (token (acl2::s03-sampled-reference-append-token reference))
                            (cached (nfix (acl2::tp-get :cached reference))))
                 (:instance s03-appending-one-token-makes-a-positive-length-and-an-uncached-suffix-in-range
                            (tape (acl2::tp-get :tape reference)) (token (acl2::s03-sampled-reference-append-token reference))
                            (cached (nfix (acl2::tp-get :cached reference)))))
           :in-theory (union-theories '(acl2::m5d-idle-numerical-p acl2::s03-sampled-tape-capacity-p
                                        acl2::s03-sampled-tape-has-an-uncached-suffix-p
                                        s03-a-normalized-cache-counter-is-natural acl2::true-listp-of-append
                                        (:type-prescription nfix) (:e true-listp) (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(make-event
  (b* ((common '(s260-source-configuration))
       (env `(s03-source-edge-environment prior pins ,common))
       (source '(mv-nth 0 (s03-observe-sampled-source-edge prior pins edge ghost)))
       (cached '(nfix (acl2::tp-get :cached reference)))
       (ram '(acl2::tp-get :ram reference))
       (cached-next '(nfix (acl2::tp-get :cached after)))
       (ram-next '(acl2::tp-get :ram after)))
    `(defthmd s03-an-idle-dispatch-with-a-preserved-reference-cache-keeps-the-actual-cache-correct
       (implies (and (equal (car pins) 1) (bitp (cadr pins))
                     (s03-reusable-sampled-parked-state-p prior ghost reference cursor rom)
                     (not (acl2::tp-get :tx reference))
                     (acl2::m5d-idle-numerical-p after rom)
                     (equal ,cached-next ,cached) (equal ,ram-next ,ram))
         (s03-sampled-ready-cache-state-p ,source after rom))
       :hints (("Goal"
                :use (stories260k-fit03-the-related-parked-clock-derives-the-physical-parser-and-all-decoded-command-strobes
                      (:instance s03-the-measured-core-busy-clear-and-reset-aliases-follow-the-service-contacts (env ,env))
                      (:instance s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
                                 (pin pins) (ram ,ram) (cursor (list 1 0 0 0 0 0 0 0 ,cached ,cached)))
                      s03-each-sampled-source-observer-record-contains-the-measured-post-edge-tx
                      (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor (common ,common)))
                :in-theory (union-theories '(s03-reusable-sampled-parked-state-p s03-sampled-ready-cache-state-p
                                             s03-idle-cache-matches-reference-p s03-trained-work-edge
                                             s03-head-contact s03-measured-paths s260-pin cons-equal
                                             car-cons cdr-cons (:e endp) (:e svar) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
