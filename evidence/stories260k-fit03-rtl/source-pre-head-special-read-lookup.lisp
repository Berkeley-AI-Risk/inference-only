(in-package "SV")
(include-book "source-observer" :dir :fit14-greedy-rtl
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-a-read-lane-with-another-name-does-not-shadow-a-role
  (implies (and (not (equal role bank)) (not (equal role :unobserved-enable)))
    (equal (assoc-equal role (append (s260-observed-lane gate bank address word) rest))
           (assoc-equal role rest)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-observed-lane assoc-equal binary-append
                                        car-cons cdr-cons (:e equal) (:e eql) (:e endp) (:e atom))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-a-role-outside-the-local-inventory-is-looked-up-after-the-local-rows
  (implies (and role (not (assoc-equal role banks)) (not (equal role :unobserved-enable)))
    (equal (assoc-equal role (append (s260-local-bank-rows banks nil pre post) rest))
           (assoc-equal role rest)))
  :hints (("Goal"
           :induct (len banks)
           :expand ((assoc-equal role banks) (s260-local-bank-rows banks nil pre post))
           :in-theory (union-theories '(len endp atom member-equal binary-append
                                        acl2::associativity-of-append
                                        s03-a-read-lane-with-another-name-does-not-shadow-a-role
                                        car-cons cdr-cons acl2::default-car acl2::default-cdr
                                        (:e equal) (:e endp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(generalize eliminate-destructors)))))

(local (defthmd s03-a-different-cache-half-cannot-shadow-a-physical-read-role
  (implies (and (not (equal role bank)) (not (equal role :unobserved-enable)))
    (equal (assoc-equal role (append (s260-kv-half-row bank unit half nil pre post) rest))
           (assoc-equal role rest)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-kv-half-row
                                        s03-a-read-lane-with-another-name-does-not-shadow-a-role)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-tape-row-cannot-shadow-a-rom-role
  (implies (and (not (equal role :tape)) (not (equal role :unobserved-enable)))
    (equal (assoc-equal role (append (s260-tape-row nil pre post) rest))
           (assoc-equal role rest)))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s03-a-read-lane-with-another-name-does-not-shadow-a-role
                                        (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-an-enabled-tape-row-is-the-selected-tape-lookup
  (implies (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
    (equal (assoc-equal :tape (append (s260-tape-row nil pre post) rest))
           (car (s260-tape-row nil pre post))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane assoc-equal binary-append
                                        car-cons cdr-cons (:e endp) (:e eql) (:e eq) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-full-physical-read-observer-finds-a-rom-role-in-the-measured-rom-rows
  (implies (member-equal role '(:weights :rotary :exp))
    (equal (assoc-equal role (s260-source-access-rows nil pre post))
           (assoc-equal role (s260-rom-rows pre post))))
  :hints (("Goal"
           :cases ((equal role :weights) (equal role :rotary))
           :in-theory (union-theories '(s260-source-access-rows
                                        s03-a-role-outside-the-local-inventory-is-looked-up-after-the-local-rows
                                        s03-a-different-cache-half-cannot-shadow-a-physical-read-role
                                        s03-the-tape-row-cannot-shadow-a-rom-role
                                        member-equal car-cons cdr-cons (:e assoc-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-full-physical-read-observer-finds-the-tape-role-in-the-measured-tape-row
  (implies (equal (s260-pin '("tape_ram" . "CEB") pre) 1)
    (equal (assoc-equal :tape (s260-source-access-rows nil pre post))
           (car (s260-tape-row nil pre post))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-source-access-rows
                                        s03-a-role-outside-the-local-inventory-is-looked-up-after-the-local-rows
                                        s03-a-different-cache-half-cannot-shadow-a-physical-read-role
                                        s03-an-enabled-tape-row-is-the-selected-tape-lookup
                                        (:e assoc-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
