(in-package "SV")
(include-book "source-sampled-pre-head-issue-class-coverage"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-simple-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-projection-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-wide-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-exponential-slot"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-bounded-operation-code-selects-its-simple-product-or-iterative-class
  (implies (unsigned-byte-p 4 code)
    (let ((op (nth code *s14-operation-order*)))
      (and (equal (posp (s03-simple-issue-argument-count op))
                  (if (member-equal code '(0 3 4 8 10 12 13)) t nil))
           (equal (if (member-equal op '(:mul :mac :msub)) t nil)
                  (if (member-equal code '(5 6 7)) t nil))
           (equal (if (member-equal op '(:isqrt :div)) t nil)
                  (if (member-equal code '(9 11)) t nil)))))
  :hints (("Goal"
           :cases ((equal code 0) (equal code 1) (equal code 2) (equal code 3)
                   (equal code 4) (equal code 5) (equal code 6) (equal code 7)
                   (equal code 8) (equal code 9) (equal code 10) (equal code 11)
                   (equal code 12) (equal code 13) (equal code 14) (equal code 15))
           :in-theory (enable member-equal s03-simple-issue-argument-count unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(make-event
  (b* ((rom '(acl2::stories260k-fixed-rom))
       (common '(s260-source-configuration))
       (fetch-env `(s03-source-edge-environment prior fetch-pin ,common))
       (fetch `(mv-nth 1 (s03-work-edge ,fetch-env)))
       (fetched `(mv-nth 0 (s03-work-edge ,fetch-env)))
       (wait-env `(s03-source-edge-environment ,fetched wait-pin ,common))
       (wait `(mv-nth 1 (s03-work-edge ,wait-env)))
       (waited `(mv-nth 0 (s03-work-edge ,wait-env)))
       (issue-env `(s03-source-edge-environment ,waited issue-pin ,common))
       (issued `(mv-nth 0 (s03-work-edge ,issue-env)))
       (issue `(mv-nth 1 (s03-work-edge ,issue-env)))
       (held `(s03-service-state-after-pins hold-pins ,issued ,common))
       (retirement `(mv-nth 1 (s03-work-edge (s03-source-edge-environment ,held retire-pin ,common))))
       (entry '(list 1 0 pc 0 i j k ell pos limit))
       (code '(car (s14-progress-decode pc pos)))
       (tx `(acl2::s03-sampled-decoded-transaction ,rom sampled))
       (value `(cadddr ,tx))
       (exponential '(member-equal pc '(48 76)))
       (boundary
        `((s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
          (s14-progress-domain ,entry) (equal (s03-pre-head-saved-cursor prior) ,entry)
          (consp (acl2::tp-get :plan sampled)) (natp pc) (< 1 pc) (< pc 98)
          (s03-all-marked-scalars-agree-p prior (acl2::tp-get :ram sampled) marks)
          (acl2::m5dp-token-list-p (acl2::tp-get :tape sampled))
          (not (member-equal ,code '(9 11)))
          (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" ,fetch) 0)
          (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" ,wait) 0)
          (equal (car issue-pin) 1) (equal (s03-head-contact "cancel" ,issue) 0)
          (true-listp hold-pins) (equal (len hold-pins) 4)
          (s03-released-uncancelled-core-pin-prefix-p hold-pins ,issued ,common)
          (equal (car retire-pin) 1) (equal (s03-head-contact "cancel" ,retirement) 0)))
       (matching-store
        `(and (equal (s03-head-contact "store" ,retirement) 1)
              (equal (s03-head-contact "result" ,retirement) (loghead 64 ,value)))))
    `(progn
       (local (defthmd s03-the-fitted-pre-head-fast-cursor-selects-a-simple-or-product-result-outside-exponential
         (implies (and ,@boundary (not ,exponential))
           (or (s03-pre-head-projection-site-p pc)
               (member-equal ,code '(0 3 4 8 10 12 13))
               (member-equal ,code '(5 6 7))))
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-every-reached-pre-head-sampled-transaction-has-a-checked-issue-class (age 0))
                        (:instance stories260k-fit03-the-released-pre-head-opcode-is-the-operation-of-the-sampled-reference-transaction
                                   (rom ,rom) (age 0) (pin fetch-pin) (common ,common))
                        (:instance stories260k-fit03-every-released-live-pre-head-clock-exposes-its-decoded-operation-and-actual-execution-contacts
                                   (age 0) (pin fetch-pin) (common ,common))
                        (:instance s03-the-bounded-operation-code-selects-its-simple-product-or-iterative-class (code ,code)))
                  :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p
                                               s03-pre-head-issue-operation-covered-p member-equal
                                               car-cons cdr-cons (:e equal) (:e <))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-five-release-qualified-work-pins-are-the-issue-followed-by-four-holds
         (implies (and ,@boundary)
           (and (equal (len (cons issue-pin hold-pins)) 5)
                (true-listp (cons issue-pin hold-pins))
                (s03-released-uncancelled-core-pin-prefix-p (cons issue-pin hold-pins) ,waited ,common)
                (equal (s03-service-state-after-pins (cons issue-pin hold-pins) ,waited ,common) ,held)))
         :hints (("Goal"
                  :expand ((s03-released-uncancelled-core-pin-prefix-p (cons issue-pin hold-pins) ,waited ,common)
                           (s03-service-state-after-pins (cons issue-pin hold-pins) ,waited ,common))
                  :use ((:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                                   (prior ,waited) (pins issue-pin) (common ,common)))
                  :in-theory (union-theories '(len true-listp endp car-cons cdr-cons (:e equal) (:e binary-+))
                                             (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-simple-and-product-slots-retire-the-exact-sampled-value
         (implies (and ,@boundary (not ,exponential))
           ,matching-store)
         :hints (("Goal"
                  :use (s03-the-fitted-pre-head-fast-cursor-selects-a-simple-or-product-result-outside-exponential
                        s03-the-five-release-qualified-work-pins-are-the-issue-followed-by-four-holds
                        stories260k-fit03-a-released-simple-instruction-after-tape-intake-retires-its-sampled-reference-value
                        (:instance stories260k-fit03-a-released-wide-pre-head-slot-retires-its-exact-sampled-reference-value
                                   (work-pins (cons issue-pin hold-pins)))
                        (:instance stories260k-fit03-a-released-trained-projection-retires-its-exact-sampled-reference-value
                                   (work-pins (cons issue-pin hold-pins))))
                  :in-theory (union-theories '(natp posp car-cons cdr-cons (:e consp)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (local (defthmd s03-the-exponential-slot-retires-the-encoded-sampled-result
         (implies (and ,@boundary ,exponential (s03-exponential-response-safe-p ,fetch))
           ,matching-store)
         :hints (("Goal"
                  :use ((:instance stories260k-fit03-a-released-exponential-slot-retires-its-exact-sampled-reference-value
                                   (request-pin wait-pin))
                        (:instance s03-the-matched-released-exponential-issue-receives-the-exact-safe-reference-response
                                   (request-pin wait-pin))
                        (:instance bitops::unsigned-byte-p-incr (bitops::a 31) (bitops::b 64) (bitops::x ,value)))
                  :in-theory (union-theories '(acl2::loghead-identity (:e natp) (:e <) (:e equal)) (theory 'minimal-theory))
                  :do-not '(preprocess)
                  :do-not-induct t))))
       (defthmd stories260k-fit03-every-released-noniterative-slot-after-the-opening-pair-retires-its-sampled-value
         (implies (and ,@boundary (implies ,exponential (s03-exponential-response-safe-p ,fetch)))
           ,matching-store)
         :hints (("Goal"
                  :use (s03-the-simple-and-product-slots-retire-the-exact-sampled-value
                        s03-the-exponential-slot-retires-the-encoded-sampled-result)
                  :in-theory (theory 'minimal-theory)
                  :do-not '(preprocess)
                  :do-not-induct t))))))
