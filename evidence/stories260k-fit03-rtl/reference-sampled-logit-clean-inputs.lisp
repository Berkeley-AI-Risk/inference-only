(in-package "ACL2")
(include-book "reference-sampled-head-normalized-marks"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-normalization-marked-shadow"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "reference-sampled-logit-cached-equivalence"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "std/lists/sets" :dir :system))
(local (include-book "std/lists/append" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthm s03-a-member-of-the-normalization-bank-keys-identifies-its-lane
  (implies (and (member-equal key (m5d-vector-keys :n bound))
                (natp bound) (<= bound 64))
    (and (unsigned-byte-p 6 (cdr key))
         (equal key (m5d-key (list :n (cdr key))))))
  :hints (("Goal"
           :induct (m5d-vector-keys :n bound)
           :in-theory (enable m5d-vector-keys m5d-key last butlast take
                              unsigned-byte-p integer-range-p)))
  :rule-classes nil))

(local (defthmd s03-the-full-head-key-list-is-covered-by-normalization-and-the-other-head-keys
  (subsetp-equal *m5d-head-writes*
                 (append (m5d-vector-keys :n 64) *s03-normalized-head-difference-keys*))
  :hints (("Goal" :in-theory (union-theories '((:e m5d-vector-keys) (:e binary-append)
                                               (:e subsetp-equal))
                                             (theory 'minimal-theory))))))

(local (defthmd s03-a-head-key-outside-the-logit-and-scalar-keys-belongs-to-normalization
  (implies (and (member-equal key *m5d-head-writes*)
                (not (member-equal key *s03-normalized-head-difference-keys*)))
    (member-equal key (m5d-vector-keys :n 64)))
  :hints (("Goal"
           :use (s03-the-full-head-key-list-is-covered-by-normalization-and-the-other-head-keys
                 (:instance subsetp-member (a key) (x *m5d-head-writes*)
                            (y (append (m5d-vector-keys :n 64) *s03-normalized-head-difference-keys*))))
           :in-theory (union-theories '(member-of-append) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-all-remaining-differences-at-the-ready-head-are-confined-to-logits-and-scalars
  (implies (and (subsetp-equal dirty *m5d-head-writes*)
                (s03-marked-normalization-lanes-are-clean-p marks dirty)
                (s03-reference-scratch-plan-ready-p
                  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) 0 marks)
                (member-equal key dirty))
    (member-equal key *s03-normalized-head-difference-keys*))
  :hints (("Goal"
           :use (s03-a-head-key-outside-the-logit-and-scalar-keys-belongs-to-normalization
                 (:instance s03-a-member-of-the-normalization-bank-keys-identifies-its-lane (bound 64))
                 (:instance stories260k-fit03-the-ready-logit-clear-and-mac-plan-requires-every-normalized-input-lane-to-be-defined
                            (lane (cdr key)))
                 (:instance s03-marked-normalization-lanes-are-clean-p-necc (lane (cdr key)))
                 (:instance subsetp-member (a key) (x dirty) (y *m5d-head-writes*)))
           :in-theory (union-theories '((:e natp) (:e <) (:e m5d-vector-keys))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd stories260k-fit03-the-ready-logit-clear-state-agrees-with-the-canonical-shadow-on-all-head-inputs
  (implies (and (s03-sampled-core-fresh-shadow-p rom sampled greedy tail shadow dirty)
                (subsetp-equal dirty *m5d-head-writes*)
                (s03-marked-normalization-lanes-are-clean-p marks dirty)
                (s03-reference-scratch-plan-ready-p
                  (list (s03-reference-head-clear-block pos) (s03-reference-head-logit-block pos)) 0 marks))
    (m5d-agree *s03-normalized-head-difference-keys* (tp-get :ram sampled) shadow))
  :hints (("Goal"
           :use ((:instance s03-all-remaining-differences-at-the-ready-head-are-confined-to-logits-and-scalars
                            (key (m5d-agree-witness *s03-normalized-head-difference-keys* (tp-get :ram sampled) shadow)))
                 (:instance m5d-agree-necc
                            (key (m5d-agree-witness *s03-normalized-head-difference-keys* (tp-get :ram sampled) shadow))
                            (a (tp-get :ram greedy)) (b shadow)))
           :expand ((m5d-agree *s03-normalized-head-difference-keys* (tp-get :ram sampled) shadow))
           :in-theory (union-theories '(s03-sampled-core-fresh-shadow-p s03-reference-core-matches-p s03-reference-core-data
                                        m5d-cache-shadow-p car-cons cdr-cons cons-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t)))
