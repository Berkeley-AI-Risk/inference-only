(in-package "SV")
(include-book "source-uncancelled-core-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-head-mac-phase-clock-boundary"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/take" :dir :system))
(local (include-book "std/lists/nthcdr" :dir :system))

(defthmd s03-released-uncancelled-core-history-concatenates-at-the-exact-source-state
  (equal (s03-released-uncancelled-core-pin-prefix-p (append prefix suffix) prior common)
         (and (s03-released-uncancelled-core-pin-prefix-p prefix prior common)
              (s03-released-uncancelled-core-pin-prefix-p
                suffix (s03-service-state-after-pins prefix prior common) common)))
  :hints (("Goal" :induct (s03-service-state-after-pins prefix prior common)
           :in-theory (e/d (s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p)
                           (s03-configured-source-edge s03-work-edge s03-source-edge-environment)))))

(defthmd s03-split-released-uncancelled-core-history-at-any-physical-prefix-length
  (b* ((prefix (take count pins))
       (rest (nthcdr count pins))
       (midpoint (s03-service-state-after-pins prefix prior common)))
    (implies (and (natp count) (<= count (len pins)) (true-listp pins)
                  (s03-released-uncancelled-core-pin-prefix-p pins prior common))
      (and (true-listp prefix) (equal (len prefix) count)
           (true-listp rest) (equal (len rest) (- (len pins) count))
           (s03-released-uncancelled-core-pin-prefix-p prefix prior common)
           (s03-released-uncancelled-core-pin-prefix-p rest midpoint common)
           (equal (s03-service-state-after-pins rest midpoint common)
                  (s03-service-state-after-pins pins prior common)))))
  :hints (("Goal"
           :use ((:instance acl2::append-of-take-and-nthcdr (n count) (x pins))
                 (:instance s03-configured-row-prefix-and-suffix-states-compose
                            (prefix (take count pins)) (suffix (nthcdr count pins)))
                 (:instance s03-released-uncancelled-core-history-concatenates-at-the-exact-source-state
                            (prefix (take count pins)) (suffix (nthcdr count pins))))
           :in-theory (e/d (acl2::len-of-take acl2::len-of-nthcdr acl2::true-listp-of-nthcdr)
                           (s03-service-state-after-pins s03-released-uncancelled-core-pin-prefix-p take nthcdr))
           :do-not-induct t)))
