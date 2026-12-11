(in-package "SV")
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(defund s03-measured-core-write-rows (pre post)
  (append (s260-local-bank-rows *s14-model-banks* t pre post)
          (s260-kv-half-row :kc "kc_mem_bank" 0 t pre post)
          (s260-kv-half-row :kc "kc_mem_bank" 1 t pre post)
          (s260-kv-half-row :vc "vc_mem_bank" 0 t pre post)
          (s260-kv-half-row :vc "vc_mem_bank" 1 t pre post)))

(local (defthm s03-the-raw-bank-and-plane-lanes-are-proper-write-lists
  (and (true-listp (s260-observed-lane flag bank key word))
       (true-listp (s260-kv-half-row bank unit half t pre post)))
  :hints (("Goal" :in-theory (enable s260-kv-half-row s260-observed-lane)))))

(local (defthm s03-the-list-of-local-write-rows-is-proper
  (true-listp (s260-local-bank-rows banks t pre post))
  :hints (("Goal"
           :induct (s260-local-bank-rows banks t pre post)
           :in-theory (e/d (s260-local-bank-rows)
                           (s260-observed-lane s260-scalar-write-gate s260-pin-word
                            s260-core-pin s260-pin s260-address-from-pins))))))

(local (defthmd s03-the-service-tape-write-suffix-is-unchanged-by-appending-no-rows
  (equal (append (s260-tape-row t pre post) nil) (s260-tape-row t pre post))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane binary-append
                                        car-cons cdr-cons (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-combined-source-write-list-places-the-service-tape-last
  (equal (s260-source-access-rows t pre post)
         (append (s03-measured-core-write-rows pre post) (s260-tape-row t pre post)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-source-access-rows s03-measured-core-write-rows
                                        s03-the-service-tape-write-suffix-is-unchanged-by-appending-no-rows
                                        acl2::associativity-of-append (:e not))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-taking-a-proper-write-prefix-of-the-appended-rows-recovers-it
  (implies (true-listp core)
    (equal (take (- (len (append core tape)) (len tape)) (append core tape)) core))
  :hints (("Goal" :induct (len core)
           :in-theory (enable len binary-append take true-listp)))))

(local (defthmd s03-reordering-no-read-rows-still-produces-no-read-rows
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles)
           :in-theory (enable s260-reorder-source-reads)))))

(defthmd s03-a-raw-observer-clock-without-reads-or-launches-reports-only-the-measured-core-writes
  (implies (and (not (s260-source-access-rows nil pre post))
                (not (s260-issued-computation pre post)))
    (equal (s03-core-effect-observation pre post owner earlier-reads)
           (mv (s260-effect-rows :write owner (s03-measured-core-write-rows pre post))
               nil (s260-tape-row t pre post))))
  :hints (("Goal"
           :use (s03-the-combined-source-write-list-places-the-service-tape-last
                 (:instance s03-taking-a-proper-write-prefix-of-the-appended-rows-recovers-it
                            (core (s03-measured-core-write-rows pre post)) (tape (s260-tape-row t pre post))))
           :in-theory (e/d (s03-core-effect-observation s260-issue-events s260-effect-rows
                            s03-reordering-no-read-rows-still-produces-no-read-rows
                            s03-measured-core-write-rows binary-append)
                           (s260-source-access-rows s260-issued-computation s260-local-bank-rows
                            s260-kv-half-row s260-tape-row s260-core-pin s260-pin-word))
           :do-not-induct t)))
