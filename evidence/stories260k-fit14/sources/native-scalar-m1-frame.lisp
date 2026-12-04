(in-package "SV")
(include-book "native-scalar-state" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-cold-plans" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(local (include-book "std/lists/butlast" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (acl2::set-slow-alist-action nil))

(defund s14-scalar-m1-width (bank)
 (len (nth 6 (s14-scalar-native-lane bank))))

(defund s14-native-defined-scalar-agrees (bank marks prior ram rom tape)
  (implies (acl2::s14-word-defined (list bank) marks)
     (equal (s14-scalar-actual-word bank nil prior)
            (loghead (s14-scalar-m1-width bank) (acl2::tp-read (list bank) ram rom tape)))))

(local
 (defthmd s14-scalar-m1-reads-a-key-after-putting-a-key
  (equal (acl2::tp-get a (put-assoc-equal b val s))
         (if (equal a b) val (acl2::tp-get a s)))
  :hints (("Goal" :induct (put-assoc-equal b val s) :in-theory (enable acl2::tp-get)))))

(local
 (defthmd s14-canonical-single-scalar-address-key
  (implies (and (true-listp addr) (consp addr))
    (equal (and (not (butlast addr 1)) (equal (car (last addr)) bank))
           (equal addr (list bank))))
  :hints (("Goal"
    :cases ((consp (cdr addr)))
    :in-theory (enable butlast acl2::take)
    :do-not-induct t))))

(local
 (defthmd s14-model-read-of-any-scalar-after-a-legal-store
  (implies (and (not (member-equal bank '(:rom :tape)))
                (true-listp addr) (consp addr))
    (equal (acl2::tp-read (list bank) (acl2::tp-write addr val ram) rom tape)
           (if (equal addr (list bank)) (ifix val)
               (acl2::tp-read (list bank) ram rom tape))))
  :hints (("Goal" :use (s14-canonical-single-scalar-address-key)
                 :in-theory (e/d (acl2::tp-read acl2::tp-write
                         s14-scalar-m1-reads-a-key-after-putting-a-key) (acl2::tp-get))
                   :do-not-induct t))))

(local
 (defthmd s14-marking-a-location-defines-its-exact-scalar-key
  (implies (not (natp bank))
    (equal (acl2::s14-word-defined (list bank) (acl2::s14-mark-word addr marks))
           (or (acl2::s14-word-defined (list bank) marks) (equal addr (list bank)))))
  :hints (("Goal" :use ((:instance acl2::s14-exact-definition-after-a-cold-shadow-store
                           (acl2::a (list bank)) (acl2::b addr) (acl2::marks marks)))
    :in-theory (e/d (acl2::s14-cold-group acl2::s14-cold-bit)
                 (acl2::s14-word-defined acl2::s14-mark-word))
    :do-not-induct t))))

(local
 (defthmd s14-fitted-scalar-bank-is-ordinary-and-has-a-symbolic-name
   (implies (assoc-eq bank *s14-physical-scalar-registers*)
     (and (not (natp bank)) (not (member-equal bank '(:rom :tape)))))
   :hints (("Goal" :in-theory (enable assoc-equal) :do-not-induct t))))

(defthmd s14-scalar-physical-clock-initializes-only-the-original-written-cell
 (let* ((event (s14-scalar-clock-word bank prior rst rx))
        (writep (and retirep (equal dst (list bank))))
        (next-ram (if retirep (acl2::tp-write dst val ram) ram))
        (next-marks (if retirep (acl2::s14-mark-word dst marks) marks)))
   (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
                 (bitp rst) (bitp rx)
                 (implies retirep (and (true-listp dst) (consp dst) (integerp val)))
                 (equal (cadr event) (if writep 1 0))
                 (implies writep (equal (caddr event) (loghead (s14-scalar-m1-width bank) val)))
                 (s14-native-defined-scalar-agrees bank marks prior ram rom tape))
     (s14-native-defined-scalar-agrees bank next-marks
        (s14-public-native-high prior rst rx) next-ram rom tape)))
 :hints (("Goal"
   :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge (readp nil))
         s14-fitted-scalar-bank-is-ordinary-and-has-a-symbolic-name
         (:instance s14-model-read-of-any-scalar-after-a-legal-store (addr dst))
         (:instance s14-marking-a-location-defines-its-exact-scalar-key (addr dst)))
   :in-theory (e/d (s14-native-defined-scalar-agrees s14-scalar-clock-word s14-scalar-store-step)
                 (acl2::tp-read acl2::tp-write acl2::s14-word-defined acl2::s14-mark-word
                   s14-scalar-native-lane s14-scalar-actual-word loghead
                   s14-native-half-clock s14-public-native-high s14-machine-tables (:e s14-machine-tables)))
   :do-not '(preprocess) :do-not-induct t)))

(defthmd s14-an-enabled-defined-native-scalar-fetch-copies-the-original-model-cell
 (implies (and (assoc-eq bank *s14-physical-scalar-registers*)
               (bitp rst) (bitp rx)
               (equal (car (s14-scalar-clock-word bank prior rst rx)) 1)
               (s14-native-defined-scalar-agrees bank marks prior ram rom tape)
               (acl2::s14-word-defined (list bank) marks))
   (equal (s14-scalar-actual-word bank t (s14-public-native-high prior rst rx))
          (loghead (s14-scalar-m1-width bank) (acl2::tp-read (list bank) ram rom tape))))
 :hints (("Goal" :use ((:instance s14-all-nine-scalar-stores-and-fetch-latches-on-the-real-rising-edge (readp t)))
   :in-theory (union-theories '(s14-native-defined-scalar-agrees s14-scalar-clock-word
               acl2::mv-nth (:e acl2::mv-nth) (:e zp) car-cons cdr-cons (:e bitp) (:e booleanp) (:e equal))
                     (theory 'minimal-theory))
   :do-not '(preprocess) :do-not-induct t)))
