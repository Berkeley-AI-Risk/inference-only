(in-package "SV")
(include-book "source-sampled-settings-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-settings-parse-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (fgl::def-fgl-thm s03-pushing-a-defined-settings-byte-preserves-both-128-bit-rails
  (implies (and (unsigned-byte-p 8 byte)
                (unsigned-byte-p 128 upper) (unsigned-byte-p 128 lower))
    (s03-pending-seed-word-width-p (s03-seed-capture-byte byte (4vec upper lower))))
  :rule-classes nil))

(local (defthmd s03-one-settings-byte-preserves-the-measured-seed-word-width
  (implies (and (s03-pending-seed-word-width-p prior) (unsigned-byte-p 8 byte))
    (s03-pending-seed-word-width-p (s03-seed-capture-byte byte prior)))
  :hints (("Goal"
           :use ((:instance s03-pushing-a-defined-settings-byte-preserves-both-128-bit-rails
                            (upper (4vec->upper prior)) (lower (4vec->lower prior)))
                 (:instance 4vec-elim (x prior)))
           :in-theory (union-theories '(s03-pending-seed-word-width-p)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-settings-capture-is-a-single-byte-or-empty
  (let ((captured (s03-reference-settings-payload-bytes-at-edge partial byte)))
    (or (equal captured nil) (and byte (equal captured (list byte)))))
  :hints (("Goal"
           :in-theory (union-theories '(s03-reference-settings-payload-bytes-at-edge)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-a-settings-capture-fold-of-one-defined-byte-is-one-capture
  (equal (s03-seed-payload-capture (list byte) prior)
         (s03-seed-capture-byte byte prior))
  :hints (("Goal"
           :in-theory (e/d (s03-seed-payload-capture s03-seed-capture-byte)
                           (logapp logtail))))))

(local (defthmd s03-the-payload-slice-of-a-reference-parser-prefix-is-a-true-list
  (implies (s03-parser-prefix-p partial)
    (true-listp (s03-settings-bytes-of-partial-packet partial)))
  :hints (("Goal"
           :in-theory (enable s03-parser-prefix-p s03-settings-bytes-of-partial-packet true-listp)))))

(local (defthmd s03-the-empty-settings-capture-fold-holds-the-old-four-state-word
  (implies (4vec-p old)
    (equal (s03-seed-payload-capture nil old) old))
  :hints (("Goal" :in-theory (enable s03-seed-payload-capture 4vec-fix-of-4vec)))))

(defthmd s03-a-reference-parse-step-and-its-measured-byte-preserve-the-settings-payload-relation
  (b* (((mv & next &) (acl2::ts-parse byte partial wait))
       (bytes (s03-settings-bytes-of-partial-packet partial))
       (captured (s03-reference-settings-payload-bytes-at-edge partial byte))
       (pending (s03-seed-payload-capture captured old))
       (following (s03-settings-bytes-of-partial-packet next)))
    (implies (and (s03-parser-prefix-p partial)
                  (or (null byte) (unsigned-byte-p 8 byte))
                  (s03-pending-seed-word-width-p old)
                  (s03-pending-seed-carries-settings-bytes-p bytes old))
      (s03-pending-seed-carries-settings-bytes-p following pending)))
  :hints (("Goal"
           :use (s03-the-reference-settings-capture-is-a-single-byte-or-empty
                 s03-reference-parsing-drops-the-settings-payload-or-appends-exactly-the-captured-byte
                 (:instance s03-one-settings-byte-preserves-the-measured-seed-word-width (prior old))
                 (:instance s03-one-accepted-settings-byte-extends-the-saved-payload-relation
                            (bytes (s03-settings-bytes-of-partial-packet partial)) (word old))
                 (:instance s03-a-settings-capture-fold-of-one-defined-byte-is-one-capture (prior old))
                 s03-the-payload-slice-of-a-reference-parser-prefix-is-a-true-list
                 s03-the-empty-settings-capture-fold-holds-the-old-four-state-word
                 (:instance s03-an-empty-settings-payload-can-start-at-any-measured-width-seed-word (word old))
                 (:instance s03-an-empty-settings-payload-can-start-at-any-measured-width-seed-word
                            (word (s03-seed-capture-byte byte old))))
           :in-theory (union-theories '(s03-pending-seed-word-width-p acl2::append-to-nil)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-physical-settings-register-and-reference-parser-keep-the-same-received-payload-prefix
  (b* (((mv next pre &) (s03-configured-source-edge prior pins common))
       (receiver (s03-receiver-state prior))
       (byte (nth 6 (s14-rx-decode receiver)))
       ((mv & reference-prefix &) (acl2::ts-parse byte partial wait))
       (old (s03-pending-settings-word prior)))
    (implies (and (equal (car pins) 1) (s14-rxp receiver)
                  (or (null byte) (unsigned-byte-p 8 byte))
                  (s03-parser-prefix-p partial)
                  (s03-parser-inputs-defined-at-clock-p pre)
                  (s03-physical-packet-header-state-p pre partial wait length core-busy sampler-busy done winner)
                  (s03-pending-seed-carries-settings-bytes-p (s03-settings-bytes-of-partial-packet partial) old))
      (s03-pending-seed-carries-settings-bytes-p
        (s03-settings-bytes-of-partial-packet reference-prefix) (s03-pending-settings-word next))))
  :hints (("Goal"
           :use (s03-the-typed-physical-parser-clock-updates-the-saved-settings-word-by-its-measured-capture
                 s03-the-saved-settings-word-follows-the-byte-received-for-the-reference-payload
                 (:instance s03-a-reference-parse-step-and-its-measured-byte-preserve-the-settings-payload-relation
                            (byte (nth 6 (s14-rx-decode (s03-receiver-state prior))))
                            (old (s03-pending-settings-word prior))))
           :in-theory (union-theories '(s03-pending-seed-word-width-p)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
