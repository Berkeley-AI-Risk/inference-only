; Bind the saved FETCH entry to the literal pin prefix before its first sample.
(in-package "SV")

(include-book "native-joint-v2-prefix-storage" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-v2-before-first-fetch (prefix)
  (b* ((ref (car (cddddr prefix))) (past (caddr (cddddr (cddddr prefix))))
       (age (acl2::tp-get :age ref)))
    (take (- (len past) age) past)))

(defund s14-v2-fetch-has-the-literal-entry-prefix-p (powerup prefix)
  (b* (((list & & & & ref & & & fetch & past) prefix)
       ((list entry entry-ref & first-edge r0 r1) fetch)
       (age (acl2::tp-get :age ref))
       (old-pins (s14-v2-before-first-fetch prefix))
       (entry-storage (s14-fetch-storage-prefix :x old-pins powerup)))
    (implies (and (acl2::tp-get :plan ref) (or (equal age 1) (equal age 2)))
      (and (<= age (len past))
           (equal past (append old-pins (if (equal age 1) (list (list 1 r0))
                                         (list (list 1 r0) (list 1 r1)))))
           (equal first-edge (1+ (len old-pins)))
           (equal entry (car entry-storage))
           (equal entry-ref (caddr entry-storage))))))

(defthmd s14-v2-the-compulsory-reset-has-no-recorded-fetch-prefix
  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-fetch-has-the-literal-entry-prefix-p
          s14-v2-prefix-after-compulsory-reset (:e acl2::tp-get) (:e acl2::tp-reset)
          (:e assoc-equal) (:e equal) car-cons cdr-cons) (theory 'minimal-theory)))))

(local
 (defthmd s14-v2-take-with-one-new-pin-stops-at-the-previous-edge
   (implies (true-listp past)
     (equal (take (len past) (append past (list pins))) past))
   :hints (("Goal" :in-theory (enable acl2::take-of-append)))))

(local
 (defthmd s14-v2-appending-a-pin-keeps-the-prefix-one-before-the-old-end
   (implies (true-listp past)
     (equal (take (+ (len past) -1) (append past (list pins)))
            (take (+ (len past) -1) past)))
   :hints (("Goal" :in-theory (enable acl2::take-of-append)))))

(local
 (defthmd s14-v2-the-new-edge-preserves-both-possible-fetch-cuts
   (let ((n (len past)))
     (and (equal (+ (+ n 1) -1) n)
          (equal (+ (+ n 1) -2) (+ n -1))
          (<= 1 (+ n 1))
          (implies (<= 1 n) (<= 2 (+ n 1)))))))

(local
 (defthmd s14-v2-second-field-is-the-same-fixed-list-position
   (equal (nth 1 fields) (cadr fields))
   :hints (("Goal" :in-theory (enable nth)))))

(local
 (defthm s14-v2-the-second-fetch-pin-extends-the-same-earlier-prefix
   (implies (equal past (append earlier (list first-pin)))
     (equal (append past (list second-pin)) (append earlier (list first-pin second-pin))))
   :rule-classes nil
   :hints (("Goal" :in-theory (enable acl2::associativity-of-append)))))

(defthmd s14-v2-the-next-pin-keeps-the-saved-fetch-at-its-actual-history-endpoint
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & &) prefix))
    (implies (and (equal pins (list (car pins) (cadr pins)))
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix))
      (s14-v2-fetch-has-the-literal-entry-prefix-p powerup (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) 0)
            (equal (acl2::tp-get :age (car (cddddr prefix))) 1))
    :use ((:instance s14-positive-age-original-service-successor-retains-its-slot-fields
             (rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix))) (edge (caddr prefix)))
          (:instance acl2::m5ds-phase-run-has-old-busy (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-v2-the-second-fetch-pin-extends-the-same-earlier-prefix
             (past (caddr (cddddr (cddddr prefix))))
             (earlier (take (+ (len (caddr (cddddr (cddddr prefix)))) -1)
                            (caddr (cddddr (cddddr prefix)))))
             (first-pin (list 1 (car (cddddr (car (cddddr (cddddr prefix)))))))
             (second-pin pins)))
    :in-theory (union-theories '(s14-v2-fetch-has-the-literal-entry-prefix-p s14-v2-before-first-fetch
          s14-v2-prefix-storage-origin-p s14-v2-prefix-clock s14-actual-two-fetch-path-next
          s14-v2-take-with-one-new-pin-stops-at-the-previous-edge
          s14-v2-appending-a-pin-keeps-the-prefix-one-before-the-old-end
          s14-v2-the-new-edge-preserves-both-possible-fetch-cuts
          s14-v2-second-field-is-the-same-fixed-list-position
          acl2::associativity-of-append (:type-prescription take) acl2::append-of-cons
          acl2::len-of-append acl2::len-of-cons (:type-prescription len)
          (:e equal) (:e binary-+) (:e unary--) (:e zp) (:e nfix) (:e <) (:e natp) (:e posp)
          (:e endp) (:e nth) (:e len) nfix nth natp posp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
