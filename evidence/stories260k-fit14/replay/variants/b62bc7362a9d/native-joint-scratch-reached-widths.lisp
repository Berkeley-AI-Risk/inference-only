; Supply the exact original integer to the fitted scratch FETCH and STORE owners.
(in-package "SV")

(include-book "reference-fitted-scratch-observer-widths" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "native-joint-scratch-observer-row" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-joint-reference-prefix" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-original-decode-coordinates" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-effect-store-sample" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (in-theory (disable acl2::stories260k-fixed-rom (:e acl2::stories260k-fixed-rom)
  acl2::tp-reset (:e acl2::tp-reset) acl2::tp-get acl2::tp-read acl2::tp-decode
  acl2::tp-transaction acl2::m5d-inflight acl2::m5d-cursor-transaction
  acl2::m5d-live-coordinate-p acl2::m5d-reference-cache-shadows-through
  m5d-vg-cursor-view s14-public-native-pre s14-public-native-post (tau-system))))

(local
 (defthmd s14-scratch-member-has-its-key-in-the-original-argument-list
   (implies (and (consp arg) (member-equal arg operands))
     (assoc-equal (acl2::tp-address arg env) (acl2::tp-args operands env ram rom tape)))
   :hints (("Goal" :induct (acl2::tp-args operands env ram rom tape)
     :in-theory (e/d (acl2::tp-args) (acl2::tp-read acl2::tp-index))))))

(local
 (defthm s14-appending-a-rom-request-preserves-the-original-scratch-argument
   (implies (assoc-equal key args)
     (assoc-equal key (append args extra)))
   :hints (("Goal" :induct (append args extra)))))

(local
 (defthmd s14-scratch-member-of-decoded-operands-is-an-original-transaction-argument
   (implies (and (consp arg) (member-equal arg (cddar dec)))
     (assoc-equal (acl2::tp-address arg (cadr dec))
                  (cadr (acl2::tp-transaction dec ram rom tape))))
   :hints (("Goal"
     :use ((:instance s14-scratch-member-has-its-key-in-the-original-argument-list
             (operands (cddar dec)) (env (cadr dec))))
     :in-theory (enable acl2::tp-transaction)
     :do-not-induct t))))

(local
 (defthmd s14-scratch-key-types-its-array-bank-and-index
  (implies (and (assoc-eq (car arg) acl2::*s14-scratch-layout*)
                (s14-scratch-address-keyp (s14-scratch-instruction-address arg prior rx)))
    (and (consp arg) (consp (cdr (s14-scratch-instruction-address arg prior rx)))
         (equal (car (s14-scratch-instruction-address arg prior rx)) (car arg))))
  :hints (("Goal"
    :in-theory (e/d (s14-scratch-address-keyp s14-scratch-m1-key s14-scratch-instruction-address
                     acl2::tp-address)
                    (s14-scratch-board-coordinate s14-scratch-logical-counter-inputs
                     s14-scratch-logical-rowp s14-scratch-two-index-bankp s14-flat-address))
    :do-not-induct t))))

(defthmd s14-running-fitted-cursor-is-the-original-scratch-width-site
  (b* ((view (m5d-vg-cursor-view prior))
       (pc (nth 2 view)) (age (nth 3 view))
       (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
       (ell (nth 7 view)) (pos (nth 8 view)) (limit (nth 9 view)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase pins ref) :run))
      (acl2::m5d-original-scratch-site-p pc age i j k ell pos limit ref)))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original)
    :in-theory (union-theories '(acl2::m5d-original-scratch-site-p s14-joint-service-agrees
      m5ds-cursor-cache-and-tape m5ds-cache-engine-invariant m5d-active-state-p m5d-canonical-running)
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defund s14-fitted-scratch-original-decode (prior)
  (let* ((view (m5d-vg-cursor-view prior))
         (pc (nth 2 view)) (i (nth 4 view)) (j (nth 5 view)) (k (nth 6 view))
         (ell (nth 7 view)) (pos (nth 8 view)))
    (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                      (acl2::m5d-pc-index pc ell pos i j k)))))

(local
 (defthmd s14-selected-native-scratch-key-is-an-argument-of-the-original-transaction
  (let* ((rx (cadr pins)) (key (s14-scratch-instruction-address arg prior rx))
         (bank (car arg)) (ins (s14-scratch-board-instruction prior rx)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (assoc-eq bank acl2::*s14-scratch-layout*)
                  (member-equal arg (cddr ins)))
      (and (equal (car key) bank) (consp (cdr key))
           (assoc-equal key (cadr (acl2::m5d-inflight rom ref))))))
  :hints (("Goal"
    :use (s14-joint-running-effect-cursor-and-transaction-are-the-original
          s14-running-joint-service-discharges-the-actual-scratch-address-domain
          (:instance s14-physical-scratch-address-counters-are-the-current-cursor-coordinates (rx (cadr pins)))
          (:instance s14-every-ordinary-live-board-operand-has-its-original-m1-key (rx (cadr pins)))
          (:instance s14-scratch-key-types-its-array-bank-and-index (rx (cadr pins)))
          (:instance s14-literal-original-live-decode-matches-the-fitted-instruction-and-address-counters
            (pc (nth 2 (m5d-vg-cursor-view prior))) (age (nth 3 (m5d-vg-cursor-view prior)))
            (i (nth 4 (m5d-vg-cursor-view prior))) (j (nth 5 (m5d-vg-cursor-view prior)))
            (k (nth 6 (m5d-vg-cursor-view prior))) (ell (nth 7 (m5d-vg-cursor-view prior)))
            (pos (nth 8 (m5d-vg-cursor-view prior))) (limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-every-fitted-operand-and-destination-address-agrees-at-the-matching-original-cursor
            (rx (cadr pins)) (env (cadr (s14-fitted-scratch-original-decode prior))))
          (:instance s14-scratch-member-of-decoded-operands-is-an-original-transaction-argument
            (dec (s14-fitted-scratch-original-decode prior)) (ram (acl2::tp-get :ram ref))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-fitted-scratch-original-decode s14-scratch-board-instruction
          s14-scratch-instruction-address acl2::m5d-cursor-transaction
          nth (:e nth) (:e zp) (:e binary-+) car-cons cdr-cons (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-reached-scratch-fetch-supplies-the-exact-original-integer-observer-row
  (b* ((rom (acl2::stories260k-fixed-rom))
       (rx (cadr pins)) (bank (car arg)) (lane (s14-native-scratch-row bank))
       (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
       (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
       (key (s14-scratch-instruction-address arg prior rx)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (assoc-eq bank acl2::*s14-scratch-layout*)
                  (member-equal arg (cddr (s14-scratch-board-instruction prior rx)))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (member-equal (s14-flat-address key) defined)
                  (s14-scratch-defined-words-agree bank prior ram defined rom tape))
      (equal (s14-effect-sample-port-locations (list (list idx lane)) nil pre post)
             (list (list (car lane) idx key (acl2::tp-read key ram rom tape))))))
  :hints (("Goal"
    :use ((:instance s14-running-fitted-cursor-is-the-original-scratch-width-site
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil))))
          (:instance s14-selected-native-scratch-key-is-an-argument-of-the-original-transaction
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil))))
          (:instance acl2::m5d-original-selected-scratch-fetch-discharges-the-observer-word-width
            (acl2::history history) (acl2::edge edge) (acl2::addr (s14-scratch-instruction-address arg prior (cadr pins)))
            (acl2::pc (nth 2 (m5d-vg-cursor-view prior))) (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
            (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
            (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
            (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-a-selected-fitted-ordinary-scratch-read-row-reports-the-original-operand
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil)))))
    :in-theory (union-theories '(s14-native-scratch-row (:e equal))
      (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(local
 (defund s14-scratch-store-ports-match-the-original-footprint-p (pc)
  (let* ((bank (cadr (nth pc acl2::*m5d-scratch-site-footprints*)))
         (site (s14-effect-store-site pc))
         (lane (s14-native-scratch-row bank)))
    (implies bank
      (and (equal (nth (nth 1 site) acl2::*s14-native-event-lanes*) lane)
           (equal (nth (nth 2 site) acl2::*s14-native-event-lanes*) lane))))))

(local
 (defun s14-scratch-store-port-inventory-p (n)
  (or (zp n)
      (and (s14-scratch-store-ports-match-the-original-footprint-p (1- n))
           (s14-scratch-store-port-inventory-p (1- n))))))

(assert-event (s14-scratch-store-port-inventory-p 104))

(local
 (defthmd s14-checked-native-scratch-store-port-at-each-pc
  (implies (and (natp pc) (natp n) (< pc n) (s14-scratch-store-port-inventory-p n))
    (s14-scratch-store-ports-match-the-original-footprint-p pc))
  :hints (("Goal" :induct (s14-scratch-store-port-inventory-p n)
    :in-theory (disable s14-effect-store-site)))))

(local
 (defthmd s14-selected-native-scratch-store-port-matches-the-original-bank
  (let* ((pc (nth 2 view)) (age (nth 3 view)) (i (nth 4 view))
         (j (nth 5 view)) (k (nth 6 view)) (ell (nth 7 view))
         (pos (nth 8 view)) (limit (nth 9 view))
         (tx (acl2::m5d-fitted-prefix-transaction pc i j k ell pos rom tape))
         (bank (car (nth 2 tx))))
    (implies (and (acl2::m5d-live-coordinate-p pc age i j k ell pos limit)
                  (acl2::m5d-scratch-type bank))
      (equal (nth (s14-store-original-port pc view) acl2::*s14-native-event-lanes*)
             (s14-native-scratch-row bank))))
  :hints (("Goal"
    :use ((:instance s14-checked-native-scratch-store-port-at-each-pc (pc (nth 2 view)) (n 104))
          (:instance acl2::m5d-scratch-destination-inventory-covers-every-original-store
            (acl2::pc (nth 2 view)) (acl2::age (nth 3 view)) (acl2::i (nth 4 view))
            (acl2::j (nth 5 view)) (acl2::k (nth 6 view)) (acl2::ell (nth 7 view))
            (acl2::pos (nth 8 view)) (acl2::limit (nth 9 view)) (acl2::rom rom) (acl2::tape tape)))
    :in-theory (union-theories '(s14-scratch-store-ports-match-the-original-footprint-p
          s14-store-original-port acl2::m5d-live-coordinate-p acl2::m5d-hardware-coordinate-p
          (:e s14-scratch-store-port-inventory-p) (:e acl2::m5d-scratch-type) (:e natp) (:e <) (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scratch-original-store-clock-has-a-positive-retained-age
  (implies (s14-scratch-original-write-clock rom ref)
    (posp (acl2::tp-get :age ref)))
  :hints (("Goal"
    :in-theory (enable s14-scratch-original-write-clock acl2::tp-slot)
    :do-not-induct t))))

(defthmd s14-reached-ordinary-scratch-store-fits-the-selected-native-signed-writeback-lane
  (b* ((rom (acl2::stories260k-fixed-rom))
       (ref (car (acl2::m5d-reference-cache-shadows-through history edge rom (acl2::tp-reset) nil nil)))
       (txn (acl2::tp-get :txn ref))
       (bank (car (nth 2 txn)))
       (view (m5d-vg-cursor-view prior))
       (lane (nth (s14-store-original-port (nth 2 view) view) acl2::*s14-native-event-lanes*)))
    (implies (and (s14-joint-service-agrees rom prior phase ref)
                  (equal (acl2::m5ds-phase (list 1 rx) ref) :run)
                  (s14-scratch-original-write-clock rom ref)
                  (assoc-eq bank acl2::*s14-scratch-layout*))
      (and (equal lane (s14-native-scratch-row bank))
           (signed-byte-p (len (nth 7 lane)) (nth 3 txn)))))
  :hints (("Goal"
    :use ((:instance s14-joint-running-effect-cursor-and-transaction-are-the-original
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil))))
          (:instance s14-running-fitted-cursor-is-the-original-scratch-width-site
            (rom (acl2::stories260k-fixed-rom)) (pins (list 1 rx))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil))))
          (:instance s14-scratch-original-store-clock-has-a-positive-retained-age
            (rom (acl2::stories260k-fixed-rom))
            (ref (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                        (acl2::tp-reset) nil nil))))
          (:instance acl2::m5d-original-positive-age-retains-the-scratch-retirement-transaction
            (acl2::history history) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom)))
          (:instance acl2::m5d-reached-original-scratch-transaction-is-the-exact-fitted-prefix
            (acl2::history history) (acl2::edge edge) (acl2::rom (acl2::stories260k-fixed-rom))
            (acl2::pc (nth 2 (m5d-vg-cursor-view prior))) (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
            (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
            (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
            (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance acl2::m5d-original-ordinary-scratch-retirement-fits-the-signed-native-store-word
            (acl2::history history) (acl2::edge edge)
            (acl2::pc (nth 2 (m5d-vg-cursor-view prior))) (acl2::age (nth 3 (m5d-vg-cursor-view prior)))
            (acl2::i (nth 4 (m5d-vg-cursor-view prior))) (acl2::j (nth 5 (m5d-vg-cursor-view prior)))
            (acl2::k (nth 6 (m5d-vg-cursor-view prior))) (acl2::ell (nth 7 (m5d-vg-cursor-view prior)))
            (acl2::pos (nth 8 (m5d-vg-cursor-view prior))) (acl2::limit (nth 9 (m5d-vg-cursor-view prior))))
          (:instance s14-selected-native-scratch-store-port-matches-the-original-bank
            (view (m5d-vg-cursor-view prior)) (rom (acl2::stories260k-fixed-rom))
            (tape (acl2::tp-get :tape
                    (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                           (acl2::tp-reset) nil nil)))))
          (:instance acl2::m5d-scratch-types-match-all-fitted-layout-and-observer-rows
            (acl2::bank (car (nth 2 (acl2::tp-get :txn
                    (car (acl2::m5d-reference-cache-shadows-through history edge (acl2::stories260k-fixed-rom)
                          (acl2::tp-reset) nil nil))))))))
    :in-theory (union-theories '(acl2::m5d-original-scratch-site-p s14-native-scratch-row (:e equal))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-joined-scratch-prefix-fetch-row-is-the-exact-original-operand
  (b* ((rom (acl2::stories260k-fixed-rom)) (bank (car arg)) (rx (cadr pins))
       (joined (s14-joint-defined-scratch-prefix bank history edge rom initial initial-phase
                                                (acl2::tp-reset) nil nil))
       (prior (car joined)) (phase (cadr joined)) (ref (caddr joined))
       (defined (nth 4 joined)) (ram (acl2::tp-get :ram ref)) (tape (acl2::tp-get :tape ref))
       (lane (s14-native-scratch-row bank))
       (pre (s14-public-native-pre prior 1 rx)) (post (s14-public-native-post prior 1 rx))
       (key (s14-scratch-instruction-address arg prior rx)))
    (implies (and (natp edge)
                  (s14-joint-service-agrees rom prior phase ref)
                  (s14-joint-service-sample-ready pins rom prior ref)
                  (equal (acl2::m5ds-phase pins ref) :run)
                  (assoc-eq bank acl2::*s14-scratch-layout*)
                  (member-equal arg (cddr (s14-scratch-board-instruction prior rx)))
                  (equal (s14-probe-bit (nth 2 lane) pre) 1)
                  (member-equal (s14-flat-address key) defined)
                  (s14-scratch-defined-words-agree bank prior ram defined rom tape))
      (equal (s14-effect-sample-port-locations (list (list idx lane)) nil pre post)
             (list (list (car lane) idx key (acl2::tp-read key ram rom tape))))))
  :hints (("Goal"
    :use ((:instance s14-joined-fitted-prefix-carries-the-original-state-of-the-same-pin-history
            (rom (acl2::stories260k-fixed-rom)) (bank (car arg)) (prior initial) (phase initial-phase)
            (ref (acl2::tp-reset)) (marks nil) (defined nil) (shadow nil) (dirty nil))
          (:instance s14-reached-scratch-fetch-supplies-the-exact-original-integer-observer-row
            (prior (car (s14-joint-defined-scratch-prefix (car arg) history edge (acl2::stories260k-fixed-rom)
                           initial initial-phase (acl2::tp-reset) nil nil)))
            (phase (cadr (s14-joint-defined-scratch-prefix (car arg) history edge (acl2::stories260k-fixed-rom)
                            initial initial-phase (acl2::tp-reset) nil nil)))
            (defined (nth 4 (s14-joint-defined-scratch-prefix (car arg) history edge (acl2::stories260k-fixed-rom)
                              initial initial-phase (acl2::tp-reset) nil nil)))))
    :in-theory (theory 'minimal-theory)
    :do-not '(preprocess) :do-not-induct t)))
