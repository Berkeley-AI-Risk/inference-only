(in-package "SV")
(include-book "source-core-effect-observer"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-fetch-role-index"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))
(local (include-book "std/lists/sets" :dir :system))

(local (defthmd s03-ordering-an-empty-read-inventory-always-returns-no-rows
  (equal (s260-reorder-source-reads roles nil) nil)
  :hints (("Goal" :induct (len roles) :in-theory (enable s260-reorder-source-reads)))))

(defthmd s03-the-lookup-suffix-does-not-add-an-event-on-a-direct-fetch-clock
  (implies (and (alistp rows) (no-duplicatesp-equal (strip-cars rows))
                (subsetp-equal (strip-cars rows) direct-roles))
    (equal (s260-reorder-source-reads (append direct-roles later-roles) rows)
           (s260-reorder-source-reads direct-roles rows)))
  :hints (("Goal"
           :induct (s260-reorder-source-reads direct-roles rows)
           :in-theory (union-theories '(s260-reorder-source-reads binary-append
                                        s03-ordering-an-empty-read-inventory-always-returns-no-rows
                                        s260-no-read-rows-are-covered-by-an-empty-role-list
                                        acl2::subsetp-when-atom-right alistp car-cons cdr-cons endp atom (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors))
          ("Subgoal *1/1" :use ((:instance s260-no-read-rows-are-covered-by-an-empty-role-list)))
          ("Subgoal *1/2" :use ((:instance s260-dropping-the-first-role-preserves-physical-read-coverage (roles direct-roles))))
          ("Subgoal *1/3" :use ((:instance s260-dropping-the-first-role-preserves-physical-read-coverage (roles direct-roles))))))

(local (defthmd s03-reading-only-the-fetch-rows-gives-the-complete-observed-fetch-record
  (let* ((pc (s260-core-pin "pc" pre))
         (rows (s260-source-access-rows nil pre post))
         (writes (s260-source-access-rows t pre post))
         (tape (s260-tape-row t pre post)))
    (implies (and (natp pc) (not (s260-issued-computation pre post))
                  (equal writes tape))
      (equal (mv-nth 0 (s03-core-effect-observation pre post owner earlier-reads))
             (s260-effect-rows :read owner (s260-reorder-source-reads (cadr (nth pc *s260-mux-roles*)) rows)))))
  :hints (("Goal"
           :in-theory (e/d (s03-core-effect-observation s260-issue-events s260-effect-rows mv-nth take)
                           (s260-core-pin s260-source-access-rows s260-tape-row
                            s260-issued-computation s260-reorder-source-reads))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd s03-the-complete-measured-fetch-record-obeys-v2-for-matching-direct-operands
  (let ((pc (s260-core-pin "pc" pre)) (rows (s260-source-access-rows nil pre post)))
    (implies (and (natp pc)
                  (equal (cadr (nth pc *s260-mux-roles*)) (append direct-roles later-roles))
                  (not (s260-issued-computation pre post))
                  (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post))
                  (alistp rows) (s260-observed-read-rows-p rows)
                  (no-duplicatesp-equal (strip-cars rows)) (subsetp-equal (strip-cars rows) direct-roles)
                  (equal (len direct-roles) (len args))
                  (s03-each-numbered-fetch-role-reports-its-argument-p direct-roles args rows))
      (acl2::tp-v2-effects-okp (acl2::tp-reads args owner)
        (mv-nth 0 (s03-core-effect-observation pre post owner earlier-reads)))))
  :hints (("Goal"
           :use (s03-reading-only-the-fetch-rows-gives-the-complete-observed-fetch-record
                 (:instance s03-the-lookup-suffix-does-not-add-an-event-on-a-direct-fetch-clock
                            (rows (s260-source-access-rows nil pre post)))
                 (:instance s03-numbered-fetch-role-agreement-establishes-agreement-for-the-complete-argument-list
                            (roles direct-roles) (rows (s260-source-access-rows nil pre post)))
                 (:instance s03-matching-physical-operands-in-program-order-satisfy-the-v2-fetch-rule
                            (roles direct-roles) (rows (s260-source-access-rows nil pre post))))
           :in-theory (theory 'minimal-theory)
           :do-not '(preprocess)
           :do-not-induct t)))
