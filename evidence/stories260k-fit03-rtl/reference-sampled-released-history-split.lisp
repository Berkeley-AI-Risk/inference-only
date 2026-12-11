(in-package "ACL2")
(include-book "reference-sampled-active-transaction-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-reference-state-after-appended-pins-resumes-the-suffix-at-the-exact-boundary
  (implies (natp edge)
    (equal (s03-sampled-reference-after-pins (append prefix suffix) edge rom s)
           (s03-sampled-reference-after-pins
             suffix (+ edge (len prefix)) rom (s03-sampled-reference-after-pins prefix edge rom s))))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins prefix edge rom s)
           :in-theory (e/d (s03-sampled-reference-after-pins append len natp)
                           (ts-cycle mv-nth)))))

(defthmd s03-the-reference-release-condition-splits-at-any-history-boundary
  (implies (natp edge)
    (equal (s03-reference-service-prefix-is-released-and-uncancelled-p (append prefix suffix) edge rom s)
           (and (s03-reference-service-prefix-is-released-and-uncancelled-p prefix edge rom s)
                (s03-reference-service-prefix-is-released-and-uncancelled-p
                  suffix (+ edge (len prefix)) rom (s03-sampled-reference-after-pins prefix edge rom s)))))
  :hints (("Goal"
           :induct (s03-sampled-reference-after-pins prefix edge rom s)
           :in-theory (e/d (s03-sampled-reference-after-pins
                            s03-reference-service-prefix-is-released-and-uncancelled-p append len natp)
                           (ts-cycle mv-nth)))))
