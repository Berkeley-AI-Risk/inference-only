; Width predicates for the actual fitted FETCH and signed STORE catalog rows.
(in-package "ACL2")

(include-book "reference-fitted-scratch-reads" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(defthmd m5d-original-selected-scratch-fetch-discharges-the-observer-word-width
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (value (tp-read addr (tp-get :ram ref) rom (tp-get :tape ref)))
         (bank (car addr))
         (layout (assoc-eq bank *s14-scratch-layout*))
         (lane (assoc-eq bank *s14-native-event-lanes*)))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  layout (consp (cdr addr))
                  (assoc-equal addr (cadr (m5d-inflight rom ref))))
      (and (if (equal (nth 8 lane) 0)
               (unsigned-byte-p (cadddr layout) value)
             (signed-byte-p (cadddr layout) value))
           (signed-byte-p (len (nth 6 lane)) value)
           (implies (eq bank :prob) (unsigned-byte-p 31 value)))))
  :hints (("Goal"
    :use (m5d-reached-every-selected-ordinary-scratch-read-value-fits
          (:instance m5d-scratch-types-match-all-fitted-layout-and-observer-rows (bank (car addr))))
    :in-theory (union-theories '(m5d-scratch-read-value-fits m5d-scratch-value-fits (:e equal))
                     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd m5d-original-ordinary-scratch-retirement-fits-the-signed-native-store-word
  (let* ((rom (stories260k-fixed-rom))
         (ref (car (m5d-reference-cache-shadows-through history edge rom (tp-reset) nil nil)))
         (txn (tp-get :txn ref))
         (bank (car (nth 2 txn)))
         (layout (assoc-eq bank *s14-scratch-layout*))
         (lane (assoc-eq bank *s14-native-event-lanes*)))
    (implies (and (m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                  (tp-get :plan ref) (posp (tp-get :age ref)) layout)
      (signed-byte-p (len (nth 7 lane)) (nth 3 txn))))
  :hints (("Goal"
    :use (m5d-reached-every-ordinary-scratch-retirement-value-fits
          (:instance m5d-scratch-types-match-all-fitted-layout-and-observer-rows
             (bank (car (nth 2 (tp-get :txn
                     (car (m5d-reference-cache-shadows-through history edge (stories260k-fixed-rom)
                            (tp-reset) nil nil))))))))
    :in-theory (union-theories '(m5d-scratch-write-fits m5d-scratch-value-fits (:e equal))
                     (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
