(in-package "SV")
(include-book "source-sampled-parked-clear-to-reply"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-reference-packet-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-append-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-settings-cycle"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/nth" :dir :system))
(local (include-book "std/lists/take" :dir :system))

(local (defthmd s03-a-decoded-frame-argument-is-a-natural
  (natp (acl2::tp-token frame))
  :hints (("Goal" :in-theory (enable acl2::tp-token natp)))))

(local (defthmd s03-the-reference-tape-has-positive-length-exactly-when-nonempty
  (equal (< 0 (len tape)) (consp tape))
  :hints (("Goal" :expand ((len tape)) :in-theory (enable len)))))

(defthmd s03-the-parked-append-strobe-selects-a-valid-token-below-context-capacity
  (equal (nth 2 (s03-sampled-idle-command-actions reference))
         (if (and (acl2::s03-sampled-reference-append-token reference)
                  (< (len (acl2::tp-get :tape reference)) 128)) 1 0))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-idle-command-actions s03-reference-packet-command-effects
                            acl2::s03-sampled-reference-append-token acl2::ts-parse
                            s03-a-decoded-frame-argument-is-a-natural unsigned-byte-p integer-range-p)
                           (acl2::tp-get acl2::tp-crc acl2::tp-kind acl2::tp-token))
           :do-not-induct t)))

(defthmd s03-the-parked-start-strobe-selects-a-valid-step-on-a-nonempty-in-context-tape
  (equal (nth 3 (s03-sampled-idle-command-actions reference))
         (if (and (acl2::s03-sampled-reference-receives-step-p reference)
                  (consp (acl2::tp-get :tape reference))
                  (<= (len (acl2::tp-get :tape reference)) 128)) 1 0))
  :hints (("Goal"
           :in-theory (e/d (s03-sampled-idle-command-actions s03-reference-packet-command-effects
                            acl2::s03-sampled-reference-receives-step-p acl2::ts-parse
                            s03-the-reference-tape-has-positive-length-exactly-when-nonempty)
                           (acl2::tp-get acl2::tp-crc acl2::tp-kind acl2::tp-token))
           :do-not-induct t)))

(local (defthmd s03-a-four-or-nineteen-byte-partial-keeps-its-opcode-when-completed
  (implies (or (equal (len partial) 4) (equal (len partial) 19))
    (equal (cadr (append partial (list byte))) (cadr partial)))
  :hints (("Goal" :expand ((len partial) (len (cdr partial))
                           (append partial (list byte)) (append (cdr partial) (list byte)))
           :in-theory (enable len)))))

(local (defthmd s03-the-reference-seed-strobe-requires-a-settings-prefix-and-its-completing-byte
  (b* (((mv packet & &) (acl2::ts-parse byte partial wait)))
    (implies (and (true-listp partial) (or (not byte) (unsigned-byte-p 8 byte)))
      (equal (nth 4 (s03-reference-packet-command-effects packet length 0 0 0 0))
             (if (and (equal length 0) (equal (len partial) 19)
                      (equal (cadr partial) 3) (equal (nth 2 partial) 2)
                      (unsigned-byte-p 8 byte) (equal byte (acl2::tp-crc partial 0))) 1 0))))
  :hints (("Goal"
           :use ((:instance acl2::nth-of-append (n 2) (x partial) (y (list byte)))
                 (:instance acl2::nth-of-append (n 19) (x partial) (y (list byte))))
           :in-theory (e/d (acl2::ts-parse s03-reference-packet-command-effects
                            s03-a-four-or-nineteen-byte-partial-keeps-its-opcode-when-completed
                            acl2::take-of-append acl2::take-of-len-free unsigned-byte-p integer-range-p)
                           (acl2::tp-crc acl2::tp-token acl2::tp-kind acl2::nth-of-append))
           :do-not-induct t))))

(defthmd s03-the-parked-seed-write-strobe-selects-the-valid-settings-frame
  (let ((byte (nth 6 (acl2::tp-get :rx reference))))
    (implies (and (true-listp (acl2::tp-get :tape reference))
                  (true-listp (acl2::tp-get :partial reference))
                  (or (not byte) (unsigned-byte-p 8 byte))
                  (not (acl2::tp-get :tx reference)) (not (acl2::tp-get :plan reference))
                  (not (acl2::tp-get :phase reference)))
      (equal (nth 4 (s03-sampled-idle-command-actions reference))
             (if (s03-reference-accepts-settings-p reference) 1 0))))
  :hints (("Goal"
           :use ((:instance s03-the-reference-seed-strobe-requires-a-settings-prefix-and-its-completing-byte
                            (partial (acl2::tp-get :partial reference))
                            (byte (nth 6 (acl2::tp-get :rx reference)))
                            (wait (acl2::tp-get :wait reference))
                            (length (len (acl2::tp-get :tape reference)))))
           :in-theory (e/d (s03-sampled-idle-command-actions s03-reference-accepts-settings-p len)
                           (acl2::tp-get acl2::ts-parse acl2::tp-crc))
           :do-not-induct t)))
