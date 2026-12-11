(in-package "SV")
(include-book "source-sampled-reusable-history-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-idle-dispatch-selectors"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-sampled-context-append-p (reference)
  (and (acl2::s03-sampled-reference-append-token reference)
       (< (len (acl2::tp-get :tape reference)) 128)))

(defund s03-sampled-context-step-p (reference)
  (and (acl2::s03-sampled-reference-receives-step-p reference)
       (consp (acl2::tp-get :tape reference)) (<= (len (acl2::tp-get :tape reference)) 128)))

(local (defthmd s03-a-packet-prefix-with-each-byte-typed-is-a-proper-list
  (implies (s03-settings-byte-list-p partial) (true-listp partial))
  :hints (("Goal" :induct (s03-settings-byte-list-p partial)
           :in-theory (enable s03-settings-byte-list-p true-listp)))))

(local (defthmd s03-a-ready-idle-reference-has-a-typed-receiver-byte-and-proper-dispatch-prefix
  (b* ((receiver (s03-receiver-state source))
       (byte (nth 6 (acl2::tp-get :rx reference))))
    (implies (s03-sampled-continuation-ready-p source owner reference cursor rom)
      (and (true-listp (acl2::tp-get :tape reference)) (true-listp (acl2::tp-get :partial reference))
           (not (acl2::tp-get :plan reference)) (not (acl2::tp-get :phase reference))
           (s14-rxp receiver) (equal (s14-rx-decode receiver) (acl2::tp-get :rx reference))
           (or (not byte) (unsigned-byte-p 8 byte)))))
  :hints (("Goal"
           :use ((:instance s03-a-decoded-defined-uart-receiver-exposes-either-no-byte-or-one-eight-bit-byte
                            (receiver (s03-receiver-state source)))
                 (:instance s03-a-packet-prefix-with-each-byte-typed-is-a-proper-list
                            (partial (acl2::tp-get :partial reference))))
           :in-theory (union-theories '(s03-sampled-continuation-ready-p s03-reusable-sampled-parked-state-p
                                        s03-sampled-parked-command-state-p s03-service-command-state-matches-reference-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-ready-idle-command-selectors-and-the-actual-decoder-have-the-same-acceptance-cases
  (let ((actions (s03-sampled-idle-command-actions reference)))
    (implies (and (s03-sampled-continuation-ready-p source owner reference cursor rom)
                  (not (acl2::tp-get :tx reference)))
      (and (equal (nth 1 actions) (if (acl2::s03-sampled-reference-receives-clear-p reference) 1 0))
           (equal (nth 2 actions) (if (s03-sampled-context-append-p reference) 1 0))
           (equal (nth 3 actions) (if (s03-sampled-context-step-p reference) 1 0))
           (equal (nth 4 actions) (if (s03-reference-accepts-settings-p reference) 1 0)))))
  :hints (("Goal"
           :use (s03-a-ready-idle-reference-has-a-typed-receiver-byte-and-proper-dispatch-prefix
                 s03-a-parked-decoder-accepts-clear-exactly-when-the-reference-does
                 s03-the-parked-append-strobe-selects-a-valid-token-below-context-capacity
                 s03-the-parked-start-strobe-selects-a-valid-step-on-a-nonempty-in-context-tape
                 s03-the-parked-seed-write-strobe-selects-the-valid-settings-frame)
           :in-theory (union-theories '(s03-sampled-context-append-p s03-sampled-context-step-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
