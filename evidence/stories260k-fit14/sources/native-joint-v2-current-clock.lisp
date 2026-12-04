; Combine the running phase proofs with reset, launch, clear and idle clocks.
(in-package "SV")

(include-book "native-joint-v2-complete-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-fetch-running-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-running-interior"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-v2-nonrunning"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s14-v2-current-provider-join-requires-only-the-reached-issue-and-retirement-cases
  (b* ((rom (acl2::stories260k-fixed-rom))
       ((list & & & & ref & & & & &) prefix)
       (age (nfix (acl2::tp-get :age ref))))
    (implies (and (equal pins (list (car pins) (cadr pins)))
                  (bitp (car pins)) (bitp (cadr pins))
                  (s14-v2-complete-prefix-p powerup prefix)
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (equal age 2))
                    (and (s14-v2-prefix-selected-clock-data-p pins rom prefix)
                         (s14-v2-selected-current-issue-operands-p pins rom prefix)))
                  (implies (and (equal (acl2::m5ds-phase pins ref) :run)
                                (or (equal age 7) (equal age 127)))
                    (s14-v2-prefix-selected-clock-data-p pins rom prefix)))
      (s14-v2-clock-providers-p powerup pins prefix)))
  :hints (("Goal"
    :cases ((equal (acl2::m5ds-phase pins (car (cddddr prefix))) :run)
            (member-equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) '(0 1))
            (equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) 2)
            (member-equal (nfix (acl2::tp-get :age (car (cddddr prefix)))) '(7 127)))
    :use ((:instance acl2::m5ds-phase-run-has-old-busy
             (acl2::pins pins) (acl2::s (car (cddddr prefix))))
          (:instance s14-v2-a-qualified-bank-list-supplies-each-scalar-history
             (banks *s14-effect-banks*) (bank :a))
          (:instance s14-v2-running-fetch-clocks-satisfy-the-common-data-conditions
             (probe 0) (tape nil) (rx (cadr pins)))
          (:instance s14-v2-reached-fetch-uses-the-checked-physical-and-reference-words
             (probe 0) (tape nil) (rx (cadr pins)))
          (:instance s14-v2-running-interior-clocks-satisfy-the-common-data-conditions
             (probe 0) (tape nil) (rx (cadr pins)))
          (:instance s14-v2-legal-nonrunning-clocks-satisfy-the-common-data-conditions
             (bank :x) (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil))
          (:instance s14-v2-retained-issue-data-is-the-exact-current-store-result
             (probe 0) (rom (acl2::stories260k-fixed-rom)) (tape nil) (rx (cadr pins))))
    :in-theory (union-theories '(s14-v2-complete-prefix-p s14-v2-clock-providers-p
          s14-v2-qualified-scalar-past-list-p s14-v2-qualified-scalar-past-p
          s14-v2-selected-current-issue-operands-p member-equal nfix natp (:e nfix) (:e natp)
          (:e member-equal) (:e assoc-equal) (:e equal) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
