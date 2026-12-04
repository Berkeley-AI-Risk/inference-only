(in-package "SV")
(include-book "native-scalar-m1-frame" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-transaction" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (acl2::set-slow-alist-action nil))

(defund s14-scalar-qualified-original-clock (bank physical rx rom ref)
 (b* ((tx (s14-scratch-original-txn rom ref))
      (dst (nth 2 tx))
      (value (nth 3 tx))
      (writep (s14-scratch-original-write-clock rom ref))
      (selected (and writep (equal dst (list bank))))
      (event (s14-scalar-clock-word bank physical 1 rx)))
  (and (bitp rx)
       (implies writep (and (consp dst) (true-listp dst) (integerp value)))
       (equal (cadr event) (if selected 1 0))
       (implies selected (equal (caddr event) (loghead (s14-scalar-m1-width bank) value))))))

(local
 (defthmd s14-a-real-scalar-bank-gets-a-cold-mark-only-from-its-own-store
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (consp dst) (true-listp dst) (acl2::s14-outside-scratch (car dst)))
    (equal (acl2::s14-word-defined (list bank) (acl2::s14-mark-word dst marks))
           (acl2::s14-word-defined (list bank) marks)))
  :hints (("Goal"
    :use ((:instance acl2::s14-exact-definition-after-a-cold-shadow-store
                   (acl2::a (list bank)) (acl2::b dst) (acl2::marks marks)))
    :in-theory (e/d (acl2::s14-outside-scratch acl2::s14-cold-group acl2::s14-cold-bit assoc-equal
                     butlast last take)
                    (acl2::s14-word-defined acl2::s14-mark-word))
    :do-not-induct t))))

(defthmd s14-one-original-engine-clock-preserves-every-defined-fitted-scalar
 (b* ((next (mv-nth 0 (acl2::tp-engine rom ref)))
      (nmarks (acl2::s14-cold-actual-instruction-markers marks rom ref)))
  (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                (acl2::s14-cold-latched-destination ref)
                (s14-scalar-qualified-original-clock bank physical rx rom ref)
                (s14-native-defined-scalar-agrees bank marks physical (acl2::tp-get :ram ref) rom tape))
   (s14-native-defined-scalar-agrees bank nmarks (s14-public-native-high physical 1 rx)
                                     (acl2::tp-get :ram next) rom tape)))
 :hints (("Goal"
  :use ((:instance s14-scalar-physical-clock-initializes-only-the-original-written-cell
                (prior physical) (rst 1) (retirep (s14-scratch-original-write-clock rom ref))
                (dst (nth 2 (s14-scratch-original-txn rom ref)))
                (val (nth 3 (s14-scratch-original-txn rom ref))) (ram (acl2::tp-get :ram ref)))
        (:instance acl2::s14-original-write-clock-marks-the-actual-transaction-destination (acl2::s ref) (acl2::rom rom) (acl2::marks marks))
        (:instance s14-genuine-m1-engine-ram-advances-exactly-at-its-actual-instruction-store (s ref))
        (:instance s14-a-real-scalar-bank-gets-a-cold-mark-only-from-its-own-store
                   (dst (nth 2 (s14-scratch-original-txn rom ref)))))
  :in-theory (union-theories '(s14-scalar-qualified-original-clock
               s14-scratch-m1-updated-ram s14-native-defined-scalar-agrees (:e bitp))
                          (theory 'minimal-theory))
  :do-not '(preprocess) :do-not-induct t)))

(defun s14-scalar-genuine-engine-prefix (physical rom ref marks pins)
 (if (endp pins) (list physical ref marks)
  (b* (((mv next & &) (acl2::tp-engine rom ref)))
    (s14-scalar-genuine-engine-prefix
      (s14-public-native-high physical 1 (car pins)) rom next
      (acl2::s14-cold-actual-instruction-markers marks rom ref) (cdr pins)))))

(defun s14-scalar-qualified-original-prefix (bank physical rom ref pins)
 (declare (xargs :measure (len pins)
   :hints (("Goal" :in-theory (e/d (len) (s14-scalar-qualified-original-clock
                                         s14-public-native-high acl2::tp-engine))))))
 (if (endp pins) t
  (b* (((mv next & &) (acl2::tp-engine rom ref)))
    (and (s14-scalar-qualified-original-clock bank physical (car pins) rom ref)
         (s14-scalar-qualified-original-prefix bank (s14-public-native-high physical 1 (car pins))
                rom next (cdr pins))))))

(local
 (defthmd s14-scalar-genuine-prefix-tracks-the-exact-original-defined-words
  (let ((final (s14-scalar-genuine-engine-prefix physical rom ref marks pins)))
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                 (acl2::s14-cold-latched-destination ref)
                 (s14-scalar-qualified-original-prefix bank physical rom ref pins)
                 (s14-native-defined-scalar-agrees bank marks physical (acl2::tp-get :ram ref) rom tape))
      (s14-native-defined-scalar-agrees bank (caddr final) (car final)
                                       (acl2::tp-get :ram (cadr final)) rom tape)))
  :hints (("Goal"
   :induct (s14-scalar-genuine-engine-prefix physical rom ref marks pins)
   :in-theory (union-theories '(s14-scalar-genuine-engine-prefix s14-scalar-qualified-original-prefix
                  acl2::s14-every-original-engine-clock-preserves-the-latched-m1-destination
                  s14-one-original-engine-clock-preserves-every-defined-fitted-scalar
                  car-cons cdr-cons endp)
                (theory 'minimal-theory))))))

(local
 (defthmd s14-an-empty-cold-mark-list-defines-no-word
  (not (acl2::s14-word-defined addr nil))
  :hints (("Goal" :in-theory (e/d (acl2::s14-word-defined acl2::tp-get)
                                  (acl2::s14-cold-group acl2::s14-cold-bit))))))

(defthmd s14-every-defined-scalar-has-the-original-value-at-every-fitted-cold-prefix
  (let ((final (s14-scalar-genuine-engine-prefix physical rom ref nil pins)))
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                 (zp (nfix (acl2::tp-get :age ref)))
                 (s14-scalar-qualified-original-prefix bank physical rom ref pins)
                 (acl2::s14-word-defined (list bank) (caddr final)))
      (equal (s14-scalar-actual-word bank nil (car final))
             (loghead (s14-scalar-m1-width bank)
                (acl2::tp-read (list bank) (acl2::tp-get :ram (cadr final)) rom tape)))))
  :hints (("Goal"
    :use ((:instance s14-scalar-genuine-prefix-tracks-the-exact-original-defined-words (marks nil)))
    :in-theory (union-theories '(s14-native-defined-scalar-agrees
                                 acl2::s14-cold-latched-destination s14-an-empty-cold-mark-list-defines-no-word
                                 (:e acl2::s14-cold-group) (:e zp) (:e nth) (:e nfix))
                    (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
