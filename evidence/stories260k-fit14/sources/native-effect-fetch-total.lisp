(in-package "SV")
(include-book "native-effect-fetch-bank-value" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-fetch-board" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))
(defun s14-fetch-determined-site (pc age prior rx)
 (list pc age (s14-fetch-bank-at-board-cut pc age (s14-public-native-base 1 rx prior))))
(defun s14-fetch-selected-field-known-p (pc age env)
 (let ((kind (s14-effect-fetch-bank-family pc age)) (fields (s14-snapshot-board-fields env)))
   (case kind (:weights (integerp (nth 19 fields))) (:exp (integerp (nth 20 fields))) (otherwise t))))
(local (defthmd s14-fetch-subcase-contains-each-bank
 (implies (and (natp idx) (natp n) (< idx n))
     (member-equal (list pc age idx) (s14-effect-fetch-subcases pc age n)))
 :hints (("Goal" :induct (s14-effect-fetch-subcases pc age n)
  :in-theory (enable s14-effect-fetch-subcases member-equal natp)))))
(local (defthmd s14-fetch-membership-on-joining-two-site-lists
 (iff (member-equal v (append x y)) (or (member-equal v x) (member-equal v y)))
 :hints (("Goal" :induct (len x) :in-theory (enable member-equal)))))
(local (defthmd s14-fetch-all-phases-present-over-the-complete-site-list
 (implies (and (member-equal pc pcs) (or (eql age 0) (eql age 1)) (natp idx)
      (< idx (s14-effect-fetch-index-count (s14-effect-fetch-bank-family pc age))))
   (member-equal (list pc age idx) (s14-effect-fetch-sites pcs)))
 :hints (("Goal" :induct (len pcs)
     :in-theory (union-theories '((:induction len) s14-effect-fetch-sites s14-fetch-subcase-contains-each-bank
         s14-fetch-membership-on-joining-two-site-lists member-equal endp
         (:type-prescription s14-effect-fetch-index-count) natp) (theory 'minimal-theory))))))
(local (defthmd s14-fetch-range-contains-each-counter
 (implies (and (natp pc) (natp n) (< pc n))
    (member-equal pc (s14-native-enable-site-range n)))
 :hints (("Goal" :induct (s14-native-enable-site-range n) :in-theory (enable s14-native-enable-site-range member-equal natp)))))
(local (defthmd s14-fetch-valid-site-index-is-in-the-original-program
 (implies (and (natp pc) (< pc 104)) (member-equal pc (reverse (s14-native-enable-site-range 104))))
 :hints (("Goal" :use ((:instance s14-fetch-range-contains-each-counter (n 104)))
   :in-theory (disable s14-native-enable-site-range (s14-native-enable-site-range) member-equal)
   :do-not-induct t))))
(local (defthmd s14-fetch-bank-cut-has-a-represented-index
 (implies (s14-fetch-selected-field-known-p pc age env)
   (let ((idx (s14-fetch-bank-at-board-cut pc age env)) (n (s14-effect-fetch-index-count (s14-effect-fetch-bank-family pc age))))
     (and (natp idx) (< idx n))))
 :hints (("Goal" :use s14-fetch-selected-physical-bank-is-the-upper-four-weight-address-bits-or-the-exp-endpoint
   :in-theory (e/d (s14-fetch-selected-field-known-p s14-effect-fetch-index-count)
              (s14-fetch-bank-at-board-cut s14-effect-fetch-bank-family s14-snapshot-board-fields))
   :do-not-induct t))))
(defthmd s14-fetch-a-legal-original-pc-and-aged-clock-determine-an-actual-covered-site
 (let ((env (s14-public-native-base 1 rx prior)))
  (implies (and (natp pc) (< pc 104) (or (equal age 0) (equal age 1))
       (s14-fetch-source-cursor-p pc age (m5d-vg-cursor-view prior)) (s14-fetch-selected-field-known-p pc age env))
    (s14-fetch-pinned-site-p (s14-fetch-determined-site pc age prior rx) prior rx)))
 :hints (("Goal" :use (s14-fetch-valid-site-index-is-in-the-original-program
       (:instance s14-fetch-bank-cut-has-a-represented-index (env (s14-public-native-base 1 rx prior)))
       (:instance s14-fetch-all-phases-present-over-the-complete-site-list (pcs (reverse (s14-native-enable-site-range 104)))
         (idx (s14-fetch-bank-at-board-cut pc age (s14-public-native-base 1 rx prior)))))
   :in-theory (union-theories '(s14-fetch-pinned-site-p s14-fetch-determined-site nfix natp nth (:e zp) (:e binary-+)
      (:e reverse) (:e s14-native-enable-site-range) (:e s14-effect-fetch-sites) car-cons cdr-cons)
        (theory 'minimal-theory)) :do-not '(preprocess) :do-not-induct t)))
