; The signed reference operand and real fitted observer agree when the
; literal original service reaches an attention K/V fetch clock.
(in-package "SV")

(include-book "native-joint-alignment-history" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-joint-effect-coordinates" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-read-observer" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-kv-read-transaction" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)

(local
 (defthm s14-native-kv-age-zero-view-is-the-exact-ten-field-cursor
   (let ((view (m5d-vg-cursor-view prior)))
     (implies (and (s14-progress-domain view) (equal (nth 3 view) 0))
       (equal view (list 1 0 (nth 2 view) 0 (nth 4 view) (nth 5 view)
                         (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view)))))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-vg-cursor-view s14-public-read-fields s14-progress-domain
          nth endp (:e nth) (:e zp) (:e binary-+) (:e equal) (:e endp) (:e consp)
          (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
     :do-not-induct t))
   :rule-classes nil))

(defthmd s14-at-a-reached-attention-fetch-the-fitted-kv-observer-reads-the-exact-original-value
  (b* ((ref (car (acl2::m5d-reference-cache-shadows-through history start rom (acl2::tp-reset) nil nil)))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (ell (nth 7 view))
       (rx (cadr pins))
       (v (equal pc 51))
       (lane (s14-kv-observer-row v (m5d-rkv-bank ell)))
       (pair (nth 2 (cadr (acl2::m5d-inflight rom ref)))))
    (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (or (equal pc 43) (equal pc 51)) (equal age 0)
                  (m5d-rkv-healthy-clock prior rx)
                  (s14-kv-depth-bits-known prior))
      (and (equal (s14-probe-bit (nth 2 lane) (m5d-kv-board-low prior rx)) 1)
           (equal (s14-lane-address lane nil (m5d-kv-board-low prior rx)) (car pair))
           (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx)) (cadr pair)))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (ref (car (acl2::m5d-reference-cache-shadows-through
                        history start rom (acl2::tp-reset) nil nil))))
          s14-native-kv-age-zero-view-is-the-exact-ten-field-cursor
          (:instance s14-checked-cursor-masks-supply-the-shared-kv-running-premise (rx (cadr pins)))
          (:instance acl2::m5d-the-original-reached-attention-transaction-has-a-signed16-cache-argument
            (acl2::edge start)
            (acl2::pc (nth 2 (m5d-vg-cursor-view prior))) (acl2::age 0)
            (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
            (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
            (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior)))
            (acl2::rom rom) (acl2::history history))
          (:instance s14-fit14-observer-reports-the-original-kv-address-and-signed-operand
            (v (equal (nth 2 (m5d-vg-cursor-view prior)) 51))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))
            (rx (cadr pins))
            (ram (acl2::tp-get :ram (car (acl2::m5d-reference-cache-shadows-through
                                          history start rom (acl2::tp-reset) nil nil))))
            (tape (acl2::tp-get :tape (car (acl2::m5d-reference-cache-shadows-through
                                            history start rom (acl2::tp-reset) nil nil))))))
    :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-joint-service-agrees
          m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant
          m5d-rkv-healthy-clock m5d-rkv-reached member-equal (:e member-equal)
          (:e equal) (:e booleanp) (:e acl2::tp-reset) car-cons cdr-cons (:e car) (:e cdr))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
