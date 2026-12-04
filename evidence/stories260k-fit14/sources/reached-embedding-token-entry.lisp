(in-package "ACL2")
(include-book "reached-embedding-token-history" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "trained-embedding" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable stories260k-fixed-rom (:e stories260k-fixed-rom) tp-run-plan tp-run-block tp-read tp-write tp-decode tp-count
              tp-transaction tp-position (:e tp-position) tp-layers s14-embedding-block tp-get m5d-computational-prefix-at-site
              m5d-source-block m5d-region-blocks m5d-layout s14-reference-span s14-reference-span-is-the-m1-block-suffix (tau-system))))
(local (defthmd m5dp-pc-one-is-the-actual-embedding-span-following-one-token-load
 (and (equal (m5d-source-block 1 ell pos) (s14-embedding-block pos))
      (equal (take (car (m5d-layout 1)) (m5d-region-blocks 1 ell pos)) (list (car (tp-position pos)))))
 :hints (("Goal" :in-theory (e/d (m5d-source-block m5d-local-blocks m5d-region-blocks m5d-source-region m5d-layout s14-embedding-block
                      tp-position tp-block nth nthcdr take) (tp-layers)) :do-not-induct t))))
(local (defthmd m5dp-lookup-token-after-update
 (equal (tp-get key (put-assoc-equal other val ram)) (if (equal key other) val (tp-get key ram)))
 :hints (("Goal" :induct (put-assoc-equal other val ram) :in-theory (enable tp-get)))))
(local (defthmd m5dp-raw-token-read-after-embedding-or-token-write
 (and (equal (tp-read '(:token) (tp-write (list :x i) v ram) rom tape) (tp-read '(:token) ram rom tape))
      (equal (tp-read '(:token) (tp-write '(:token) v ram) rom tape) (ifix v)))
 :hints (("Goal" :in-theory (e/d (tp-read tp-write m5dp-lookup-token-after-update) (tp-get)) :do-not-induct t))))
(local (defthmd m5dp-all-embedding-prefixes-hold-the-same-token
 (implies (natp start)
  (equal (tp-read '(:token) (s14-reference-span n start (s14-embedding-block pos) ram rom tape) rom tape)
         (tp-read '(:token) ram rom tape)))
 :hints (("Goal" :induct (s14-reference-span n start (s14-embedding-block pos) ram rom tape)
        :in-theory (enable s14-reference-span m5dp-raw-token-read-after-embedding-or-token-write))
     ("Subgoal *1/2" :use ((:instance s14-embed-tx-address-and-value-at-an-arbitrary-lane (i start)))))))
(local (defthmd m5dp-first-original-position-block-performs-a-token-store
 (implies (natp pos)
  (equal (tp-run-plan (list (car (tp-position pos))) ram rom tape)
         (tp-write '(:token) (tp-read (list :tape pos) ram rom tape) ram)))
 :hints (("Goal" :expand ((:free (bl st) (tp-run-block 1 bl st rom tape)) (:free (bl st) (tp-run-block 0 bl st rom tape)))
   :in-theory (e/d (tp-position tp-block tp-run-plan tp-run-block tp-count tp-product tp-decode tp-transaction tp-loop-env
          tp-args tp-address tp-indices tp-index tp-value tp-get) (tp-layers tp-read tp-write)) :do-not-induct t))))
(local (defthmd m5dp-tape-read-is-the-original-list-value
 (equal (tp-read (list :tape pos) ram rom tape) (ifix (nth pos tape))) :hints (("Goal" :in-theory (enable tp-read)))))
(local (defthmd m5dp-first-original-position-block-receives-the-addressed-tape-value
 (implies (natp pos)
  (equal (tp-read '(:token) (tp-run-plan (list (car (tp-position pos))) ram rom tape) rom tape)
         (ifix (nth pos tape))))
 :hints (("Goal" :in-theory (e/d (m5dp-first-original-position-block-performs-a-token-store
                    m5dp-tape-read-is-the-original-list-value m5dp-raw-token-read-after-embedding-or-token-write)
                     (tp-position tp-run-plan tp-read)) :do-not-induct t))))
(defthmd m5dp-the-original-embedding-at-every-index-uses-the-token-from-that-tape-position
 (implies (natp pos)
    (equal (tp-read '(:token) (m5d-computational-prefix-at-site 1 index ell pos rom tape) rom tape) (ifix (nth pos tape))))
 :hints (("Goal" :use ((:instance m5d-current-fitted-instruction-starts-at-the-reached-numerical-reference-region (pc 1))
        m5dp-pc-one-is-the-actual-embedding-span-following-one-token-load
        (:instance m5dp-all-embedding-prefixes-hold-the-same-token (start 0) (n index)
            (ram (tp-run-plan (list (car (tp-position pos))) (s14-run-token-prefix pos 0 nil rom tape) rom tape)))
        (:instance m5dp-first-original-position-block-receives-the-addressed-tape-value (ram (s14-run-token-prefix pos 0 nil rom tape))))
    :in-theory (union-theories '((:e natp) (:e <)) (theory 'minimal-theory)) :do-not-induct t)))
(local (defthmd m5dp-token-list-probe-even-past-the-end
 (implies (and (m5dp-token-list-p tape) (natp pos)) (unsigned-byte-p 9 (ifix (nth pos tape))))
 :hints (("Goal" :induct (nth pos tape)
   :in-theory (enable m5dp-token-list-p unsigned-byte-p nth)))))
(defthmd m5dp-every-original-pc1-token-register-from-a-pin-prefix-is-a-true-9-bit-address
 (let* ((rom (stories260k-fixed-rom)) (view (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil))
        (tape (tp-get :tape (car view))) (ram (m5d-computational-prefix-at-site 1 index ell pos rom tape)))
    (implies (natp pos) (unsigned-byte-p 9 (tp-read '(:token) ram rom tape))))
 :hints (("Goal" :use (m5dp-original-tape-from-reset-contains-only-9-bit-vocabulary-tokens
    (:instance m5dp-token-list-probe-even-past-the-end
       (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom) (tp-reset) nil nil)))))
    (:instance m5dp-the-original-embedding-at-every-index-uses-the-token-from-that-tape-position
       (rom (stories260k-fixed-rom)) (tape (tp-get :tape (car (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom) (tp-reset) nil nil))))))
    :in-theory (theory 'minimal-theory) :do-not-induct t)))

