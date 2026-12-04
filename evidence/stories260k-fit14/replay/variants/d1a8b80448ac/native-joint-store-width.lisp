; Bind the reached original retirement range to the selected fitted STORE lane.
(in-package "SV")

(include-book "native-joint-store-address" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-reached-scalar-widths" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-scratch-writes" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "reference-fitted-kv-store-width" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags nil)
(include-book "native-joint-fetch-reference-cut" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s14-original-store-signed-width (bank)
  (cond ((member-eq bank '(:kc :vc)) 16)
        ((assoc-eq bank *s14-physical-scalar-registers*) (s14-scalar-m1-width bank))
        (t (cadr (acl2::m5d-scratch-type bank)))))

(local
 (defund s14-store-site-has-its-original-signed-width (pc)
   (let* ((bank (caadr (nth pc *s14-pc-insns*)))
          (site (s14-effect-store-site pc))
          (low (nth (nth 1 site) acl2::*s14-native-event-lanes*))
          (high (nth (nth 2 site) acl2::*s14-native-event-lanes*))
          (width (s14-original-store-signed-width bank)))
     (and (or (member-eq bank '(:kc :vc))
              (assoc-eq bank *s14-physical-scalar-registers*)
              (assoc-eq bank acl2::*s14-scratch-layout*))
          (implies (assoc-eq bank *s14-physical-scalar-registers*)
            (equal (cadr (nth pc *s14-pc-insns*)) (list bank)))
          (iff (member-eq bank '(:kc :vc)) (member-equal pc '(38 39)))
          (posp width)
          (equal (len (nth 7 low)) width)
          (equal (len (nth 7 high)) width)
          (equal (nth 8 low) 1)
          (equal (nth 8 high) 1)))))

(local
 (defun s14-store-site-widths-match (pcs)
   (if (endp pcs) t
     (and (s14-store-site-has-its-original-signed-width (car pcs))
          (s14-store-site-widths-match (cdr pcs))))))

(local (assert-event (s14-store-site-widths-match (s14-native-enable-site-range 104))))

(local
 (defthmd s14-one-listed-store-site-has-its-original-width
   (implies (and (member-equal pc pcs) (s14-store-site-widths-match pcs))
     (s14-store-site-has-its-original-signed-width pc))
   :hints (("Goal" :induct (s14-store-site-widths-match pcs)
     :in-theory (union-theories '(s14-store-site-widths-match member-equal endp car-cons cdr-cons)
        (theory 'minimal-theory))))))

(local
 (defthmd s14-store-width-site-number-is-in-the-original-range
   (implies (and (natp pc) (natp n) (< pc n))
     (member-equal pc (s14-native-enable-site-range n)))
   :hints (("Goal" :induct (s14-native-enable-site-range n)
     :in-theory (enable s14-native-enable-site-range member-equal natp)))))

(defthmd s14-every-selected-store-width-is-the-original-destination-bank-width
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (bank (caadr (s14-scratch-board-instruction prior rx)))
       (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (natp pc) (< pc 104))
      (and (or (member-eq bank '(:kc :vc))
               (assoc-eq bank *s14-physical-scalar-registers*)
               (assoc-eq bank acl2::*s14-scratch-layout*))
           (implies (assoc-eq bank *s14-physical-scalar-registers*)
             (equal (cadr (s14-scratch-board-instruction prior rx)) (list bank)))
           (iff (member-eq bank '(:kc :vc)) (member-equal pc '(38 39)))
           (posp (len (nth 7 lane)))
           (equal (len (nth 7 lane)) (s14-original-store-signed-width bank))
           (equal (nth 8 lane) 1))))
  :hints (("Goal"
    :use ((:instance s14-one-listed-store-site-has-its-original-width
             (pc (nth 2 (m5d-vg-cursor-view prior)))
             (pcs (s14-native-enable-site-range 104)))
          (:instance s14-store-width-site-number-is-in-the-original-range
            (pc (nth 2 (m5d-vg-cursor-view prior))) (n 104))
          s14-physical-scratch-address-counters-are-the-current-cursor-coordinates)
    :in-theory (union-theories '(s14-store-site-has-its-original-signed-width
           s14-scratch-board-instruction s14-store-original-port
           (:e s14-store-site-widths-match) (:e s14-native-enable-site-range)
           nth (:e zp) (:e natp) (:e <)
           (:e consp) (:e equal) (:e car) (:e cdr) car-cons cdr-cons)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defthmd s14-original-store-address-keeps-its-instruction-bank
   (equal (car (s14-scratch-instruction-address arg prior rx)) (car arg))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-instruction-address acl2::tp-address
           (:e equal) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-a-scalar-store-address-has-no-extra-coordinates
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (equal (s14-scratch-instruction-address (list bank) prior rx) (list bank)))
   :hints (("Goal"
     :in-theory (union-theories '(s14-scratch-instruction-address acl2::tp-address
           assoc-equal acl2::tp-indices (:e equal) (:e consp) (:e endp) car-cons cdr-cons)
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-store-has-the-retained-bank-and-original-cursor
   (b* ((rom (acl2::stories260k-fixed-rom))
        (view (m5d-vg-cursor-view prior))
        (pc (nth 2 view)))
     (implies (and (s14-joint-public-and-storage-alignment rom prior phase ref)
                   (equal (acl2::m5ds-phase pins ref) :run)
                   (posp (acl2::tp-get :age ref)))
       (and (natp pc) (< pc 104) (acl2::tp-get :plan ref)
            (equal (caadr (s14-scratch-board-instruction prior (cadr pins)))
                   (car (nth 2 (acl2::tp-get :txn ref))))
            (implies (assoc-eq (car (nth 2 (acl2::tp-get :txn ref))) *s14-physical-scalar-registers*)
              (equal (nth 2 (acl2::tp-get :txn ref))
                     (list (car (nth 2 (acl2::tp-get :txn ref))))))
            (acl2::m5d-original-scratch-site-p pc (nth 3 view) (nth 4 view) (nth 5 view)
              (nth 6 view) (nth 7 view) (nth 8 view) (nth 9 view) ref))))
   :hints (("Goal"
     :use ((:instance s14-joint-running-cursor-supplies-the-legal-fitted-fetch-coordinates
             (rom (acl2::stories260k-fixed-rom)))
           (:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
             (rom (acl2::stories260k-fixed-rom)))
           (:instance s14-aligned-running-scratch-destination-is-the-original-transaction-destination
             (rom (acl2::stories260k-fixed-rom)))
           s14-aligned-original-running-service-supplies-the-literal-fetch-cursor-and-tape-limit
           (:instance s14-every-selected-store-width-is-the-original-destination-bank-width
             (rx (cadr pins)))
           (:instance s14-a-scalar-store-address-has-no-extra-coordinates
             (bank (caadr (s14-scratch-board-instruction prior (cadr pins)))) (rx (cadr pins)))
           (:instance s14-original-store-address-keeps-its-instruction-bank
             (arg (cadr (s14-scratch-board-instruction prior (cadr pins)))) (rx (cadr pins))))
     :in-theory (union-theories '(s14-joint-public-and-storage-alignment s14-fetch-reference-cursor-aligned-p
           s14-scratch-original-txn acl2::nfix-when-natp posp natp zp
           acl2::m5d-original-scratch-site-p (:e <) (:e equal) car-cons cdr-cons
           nth (:e zp) (:e binary-+))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-reached-store-value-fits-its-original-signed-bank
   (b* ((rom (acl2::stories260k-fixed-rom))
        (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
        (tx (acl2::tp-get :txn ref)) (bank (car (nth 2 tx))))
     (implies (and (acl2::m5d-original-scratch-site-p pc age i j k ell pos limit ref)
                   (acl2::tp-get :plan ref) (posp (acl2::tp-get :age ref))
                   (or (member-eq bank '(:kc :vc))
                       (assoc-eq bank *s14-physical-scalar-registers*)
                       (assoc-eq bank acl2::*s14-scratch-layout*))
                   (implies (assoc-eq bank *s14-physical-scalar-registers*)
                     (equal (nth 2 tx) (list bank)))
                   (implies (member-eq bank '(:kc :vc)) (member-equal pc '(38 39))))
       (signed-byte-p (s14-original-store-signed-width bank) (nth 3 tx))))
   :hints (("Goal"
     :cases ((member-eq (car (nth 2 (acl2::tp-get :txn
               (car (acl2::m5d-reference-cache-shadows-through history edge
                      (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))) '(:kc :vc))
             (assoc-eq (car (nth 2 (acl2::tp-get :txn
               (car (acl2::m5d-reference-cache-shadows-through history edge
                      (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))
               *s14-physical-scalar-registers*))
     :use ((:instance s14-every-reached-original-scalar-retirement-fits-the-actual-lane
             (bank (car (nth 2 (acl2::tp-get :txn
                (car (acl2::m5d-reference-cache-shadows-through history edge
                       (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil)))))))
           (:instance acl2::m5d-reached-every-ordinary-scratch-retirement-value-fits
             (acl2::history history) (acl2::edge edge) (acl2::pc pc) (acl2::age age)
             (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
           (:instance acl2::m5d-reached-original-cache-store-retains-the-signed16-value
             (acl2::rom (acl2::stories260k-fixed-rom)) (acl2::history history) (acl2::edge edge)
             (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
             (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
           (:instance acl2::m5d-scratch-types-match-all-fitted-layout-and-observer-rows
             (acl2::bank (car (nth 2 (acl2::tp-get :txn
                (car (acl2::m5d-reference-cache-shadows-through history edge
                       (acl2::stories260k-fixed-rom) (acl2::tp-reset) nil nil))))))))
     :in-theory (union-theories '(s14-original-store-signed-width acl2::m5d-original-scratch-site-p
           acl2::m5d-scratch-write-fits acl2::m5d-scratch-value-fits (:e equal))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-original-retained-store-word-fits-the-selected-signed-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (view (m5d-vg-cursor-view prior))
       (pc (nth 2 view))
       (lane (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)))
    (implies (and (equal ref (car (acl2::m5d-reference-cache-shadows-through
                                  history edge rom (acl2::tp-reset) nil nil)))
                  (s14-joint-public-and-storage-alignment rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (posp (acl2::tp-get :age ref)))
      (signed-byte-p (len (nth 7 lane)) (nth 3 (acl2::tp-get :txn ref)))))
  :hints (("Goal"
    :use (s14-reached-store-has-the-retained-bank-and-original-cursor
          (:instance s14-every-selected-store-width-is-the-original-destination-bank-width
            (rx (cadr pins)))
          (:instance s14-reached-store-value-fits-its-original-signed-bank
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior)))))
    :in-theory (union-theories '((:e equal) iff) (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
