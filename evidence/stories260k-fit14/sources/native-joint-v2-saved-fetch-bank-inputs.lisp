; Preserve the selected physical bank evidence for the two saved FETCH edges.
(in-package "SV")

(include-book "native-joint-v2-fetch-chronology"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reached-fetch-bank-completion" :dir :fit14-v2-fetch-banks
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-v2-saved-fetch-bank-inputs-p (powerup prefix)
  (b* (((list & & & & ref & & & fetch & &) prefix)
       ((list & & & & r0 r1) fetch)
       (old-pins (s14-v2-before-first-fetch prefix))
       (second-pins (append old-pins (list (list 1 r0))))
       (age (acl2::tp-get :age ref)))
    (implies (and (acl2::tp-get :plan ref) (or (equal age 1) (equal age 2)))
      (and (s14-reached-fetch-bank-clock-input-list-p
             *s14-fetch-history-banks* old-pins powerup r0)
           (implies (equal age 2)
             (s14-reached-fetch-bank-clock-input-list-p
               *s14-fetch-history-banks* second-pins powerup r1))))))

(defthmd s14-v2-no-saved-fetch-bank-inputs-after-compulsory-reset
  (s14-v2-saved-fetch-bank-inputs-p powerup (s14-v2-prefix-after-compulsory-reset powerup))
  :hints (("Goal"
    :in-theory (union-theories '(s14-v2-saved-fetch-bank-inputs-p
          s14-v2-prefix-after-compulsory-reset (:e acl2::tp-get) (:e acl2::tp-reset)
          (:e assoc-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory)))))

(local
 (defthmd s14-v2-one-pin-shifts-the-saved-fetch-cut
   (implies (true-listp past)
     (let ((new-past (append past (list pins))))
       (and (equal (take (+ (+ (len past) 1) -1) new-past) past)
            (equal (take (+ (+ (len past) 1) -2) new-past)
                   (take (- (len past) 1) past)))))
   :hints (("Goal" :in-theory (enable acl2::take-of-append)))))

(local
 (defthmd s14-v2-fetch-witness-first-rx-is-the-literal-fifth-field
   (equal (nth 4 witness) (car (cddddr witness)))
   :hints (("Goal" :in-theory (enable nth)))))

(defthmd s14-v2-the-next-pin-retains-the-bank-inputs-of-the-saved-fetches
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & & past) prefix)
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (equal pins (list (car pins) (cadr pins)))
                  (acl2::m5ds-exclusive-reference-owner-p ref)
                  (s14-v2-prefix-storage-origin-p :x powerup prefix)
                  (s14-v2-fetch-has-the-literal-entry-prefix-p powerup prefix)
                  (s14-v2-saved-fetch-bank-inputs-p powerup prefix)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (or (equal age 0) (equal age 1)))
                    (s14-reached-fetch-bank-clock-input-list-p
                      *s14-fetch-history-banks* past powerup (cadr pins))))
      (s14-v2-saved-fetch-bank-inputs-p powerup
        (s14-v2-prefix-clock :x pins rom prefix))))
  :hints (("Goal"
    :cases ((equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) 0)
            (equal (acl2::tp-get :age (car (cddddr prefix))) 1))
    :use ((:instance s14-positive-age-original-service-successor-retains-its-slot-fields
             (rom (acl2::stories260k-fixed-rom)) (ref (car (cddddr prefix))) (edge (caddr prefix)))
          (:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-v2-one-pin-shifts-the-saved-fetch-cut
             (past (caddr (cddddr (cddddr prefix))))))
    :in-theory (union-theories '(s14-v2-saved-fetch-bank-inputs-p
          s14-v2-fetch-has-the-literal-entry-prefix-p s14-v2-before-first-fetch
          s14-v2-prefix-storage-origin-p s14-v2-prefix-clock s14-actual-two-fetch-path-next
          s14-v2-fetch-witness-first-rx-is-the-literal-fifth-field
          acl2::commutativity-of-+ acl2::len-of-append acl2::len-of-cons (:type-prescription len)
          (:e equal) (:e binary-+) (:e unary--) (:e zp) (:e nfix) (:e <) (:e natp) (:e posp)
          (:e endp) (:e nth) (:e len) nfix nth natp posp car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
