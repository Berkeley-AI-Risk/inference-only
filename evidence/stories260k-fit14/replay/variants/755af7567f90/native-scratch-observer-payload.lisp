(in-package "SV")
(include-book "native-scratch-post-words" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-scratch-packed-numeric" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(include-book "native-effect-engine-neutral" :uncertified-okp nil :skip-proofs-okp nil
              :defaxioms-okp nil :ttags :all)
(local (include-book "std/lists/take" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local
 (defthmd s14-certified-ordinary-scratch-output-buses-have-their-declared-width
   (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
          (names (nth 6 (s14-native-scratch-row bank))))
     (implies row
       (and (string-listp names) (true-listp names) (natp (cadddr row))
            (equal (len names) (cadddr row)))))
   :hints (("Goal"
     :in-theory (union-theories '(s14-native-scratch-row assoc-equal string-listp true-listp len nth
           (:e len) (:e nth) (:e string-listp) (:e true-listp) (:e natp) (:e consp) (:e equal) car-cons cdr-cons
           (:e car) (:e cdr) (:e zp) (:e binary-+))
        (theory 'minimal-theory))))))

(local
 (defthmd s14-scratch-real-post-response-pin-already-has-one-bit-width
   (let* ((post (s14-public-native-post prior 1 rx))
          (wire (nth bit (nth 6 (s14-native-scratch-row bank))))
          (raw (svex-env-lookup wire post)))
     (implies (and (bitp rx) (s14-scratch-visible-bitp bank bit))
       (equal (4vec-concat 1 raw 0) raw)))
   :hints (("Goal"
     :use (s14-every-physical-post-scratch-pin-is-its-actual-successor-response-bit
           (:instance 4vec-concat-associative (w1 1) (w2 1)
              (a (4vec-rsh
                   (if (equal (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) 4)
                       bit (mod bit (caddr (assoc-eq bank acl2::*s14-scratch-layout*))))
                   (svex-env-lookup
                     (s14-public-register-key (s14-scratch-read-target-path bank
                             (caddr (assoc-eq bank acl2::*s14-scratch-layout*)) bit))
                     (s14-public-native-high prior 1 rx))))
              (b 0) (c 0)))
     :in-theory (union-theories '(s14-scratch-registered-output-bit
          (:e 2vec-p) (:e 2vec->val) (:e <) (:e equal))
       (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-scratch-real-post-prefix-has-no-bits-above-its-width
   (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
          (post (s14-public-native-post prior 1 rx))
          (packed (s14-scratch-pins-packed-prefix bank n post)))
     (implies (and row (natp n) (<= n (cadddr row)) (bitp rx))
       (equal (4vec-concat n packed 0) packed)))
   :hints (("Goal"
     :induct (s14-scratch-pins-packed-prefix bank n (s14-public-native-post prior 1 rx))
     :in-theory (e/d (s14-scratch-pins-packed-prefix)
                    (4vec-concat s14-public-native-post s14-native-scratch-row)))
    ("Subgoal *1/2"
     :use ((:instance s14-scratch-real-post-response-pin-already-has-one-bit-width (bit (1- n)))
           (:instance s14-scratch-bounded-concat-preserves-the-combined-width
              (n (1- n))
              (low (s14-scratch-pins-packed-prefix bank (1- n) (s14-public-native-post prior 1 rx)))
              (high (svex-env-lookup (nth (1- n) (nth 6 (s14-native-scratch-row bank)))
                                       (s14-public-native-post prior 1 rx)))))
     :in-theory (e/d (s14-scratch-pins-packed-prefix s14-scratch-visible-bitp)
                    (4vec-concat s14-public-native-post s14-native-scratch-row))))))

(local
 (defthmd s14-scratch-observer-real-string-pin-returns-its-known-bit
   (let* ((post (s14-public-native-post prior 1 rx))
          (raw (svex-env-lookup wire post)))
     (implies (and (stringp wire) (bitp raw))
       (equal (s14-probe-bit wire post) raw)))
   :hints (("Goal"
     :use ((:instance s14-effect-actual-before-after-environments (rst 1))
           (:instance s14-reset-contact-is-real-probe-when-known
              (snapshot (s14-public-native-post prior 1 rx))))
     :in-theory (union-theories '(s14-reset-contact bitp) (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-ordinary-observer-prefix-append-adds-the-next-pin
   (let ((low (s14-probe-word wires snapshot)) (high (s14-probe-bit pin snapshot)))
     (implies (and (natp low) (bitp high))
       (equal (s14-probe-word (append wires (list pin)) snapshot)
              (+ low (* (expt 2 (len wires)) high)))))
   :hints (("Goal" :induct (len wires)
     :in-theory (e/d (s14-probe-word bitp natp len expt) (s14-probe-bit))))))

(local
 (defthmd s14-scratch-string-bus-has-a-string-at-each-valid-index
   (implies (and (string-listp wires) (natp i) (< i (len wires)))
     (stringp (nth i wires)))
   :hints (("Goal" :induct (nth i wires) :in-theory (enable nth string-listp)))))

(local
 (defthmd s14-scratch-known-low-slice-packs-by-arithmetic-shift
   (implies (and (natp n) (integerp low) (integerp high)
                 (equal (loghead n low) low))
     (equal (logapp n low high) (+ low (* (expt 2 n) high))))
   :hints (("Goal" :in-theory (e/d (logapp ash) (loghead))))))

(local
 (defthmd s14-scratch-word-report-matches-every-known-packed-prefix
   (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
          (post (s14-public-native-post prior 1 rx))
          (names (nth 6 (s14-native-scratch-row bank)))
          (packed (s14-scratch-pins-packed-prefix bank n post)))
     (implies (and row (natp n) (<= n (cadddr row)) (bitp rx) (natp packed))
       (equal (s14-probe-word (take n names) post) packed)))
   :hints (("Goal"
     :induct (s14-scratch-pins-packed-prefix bank n (s14-public-native-post prior 1 rx))
     :in-theory (e/d (s14-scratch-pins-packed-prefix)
                    (4vec-concat s14-probe-bit s14-probe-word s14-native-scratch-row
                     s14-public-native-post svex-env-lookup)))
    ("Subgoal *1/2"
     :use (s14-certified-ordinary-scratch-output-buses-have-their-declared-width
           (:instance s14-scratch-string-bus-has-a-string-at-each-valid-index
              (wires (nth 6 (s14-native-scratch-row bank))) (i (1- n)))
           (:instance acl2::take-as-append-and-nth
              (acl2::n n) (acl2::l (nth 6 (s14-native-scratch-row bank))))
           (:instance s14-scratch-real-post-response-pin-already-has-one-bit-width (bit (1- n)))
           (:instance s14-scratch-real-post-prefix-has-no-bits-above-its-width (n (1- n)))
           (:instance s14-scratch-binary-packing-has-a-known-prefix-and-high-bit
              (n (1- n))
              (low (s14-scratch-pins-packed-prefix bank (1- n) (s14-public-native-post prior 1 rx)))
              (high (svex-env-lookup (nth (1- n) (nth 6 (s14-native-scratch-row bank)))
                                      (s14-public-native-post prior 1 rx))))
           (:instance s14-scratch-observer-real-string-pin-returns-its-known-bit
              (wire (nth (1- n) (nth 6 (s14-native-scratch-row bank)))))
           (:instance s14-ordinary-observer-prefix-append-adds-the-next-pin
              (wires (take (1- n) (nth 6 (s14-native-scratch-row bank))))
              (pin (nth (1- n) (nth 6 (s14-native-scratch-row bank))))
              (snapshot (s14-public-native-post prior 1 rx))))
     :in-theory (union-theories '(s14-scratch-pins-packed-prefix s14-scratch-visible-bitp
          acl2::len-of-take acl2::nfix-when-natp s14-scratch-known-low-slice-packs-by-arithmetic-shift
          (:type-prescription svex-env-lookup) 4vec-p-of-svex-env-lookup (:type-prescription natp)
          (:definition natp) (:definition bitp) (:definition zp) (:type-prescription expt)
          (:e car) (:e cdr) (:e equal) (:e binary-+) (:e <) (:e zp) (:e integerp)
          acl2::fold-consts-in-+ acl2::commutativity-of-+
          (:meta acl2::cancel_plus-lessp-correct) (:meta acl2::cancel_plus-equal-correct))
        (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))


(defthmd s14-known-fitted-scratch-read-word-is-exactly-the-physical-observer-payload
  (let* ((row (assoc-eq bank acl2::*s14-scratch-layout*))
         (lane (s14-native-scratch-row bank))
         (word (s14-scratch-fetched-word bank (s14-public-native-high prior 1 rx))))
    (implies (and row (bitp rx) (natp word))
      (equal (s14-lane-word lane nil (s14-public-native-post prior 1 rx))
             (if (equal (nth 8 lane) 0) word (logext (cadddr row) word)))))
  :hints (("Goal"
    :use (s14-certified-ordinary-scratch-output-buses-have-their-declared-width
          s14-fitted-scratch-post-snapshot-packs-the-actual-fetched-word
          (:instance s14-scratch-word-report-matches-every-known-packed-prefix
             (n (cadddr (assoc-eq bank acl2::*s14-scratch-layout*)))))
    :in-theory (union-theories '(s14-lane-word acl2::take-of-len-free acl2::list-fix-when-true-listp acl2::nfix-when-natp
           assoc-equal (:e natp) (:e len) (:e equal) (:e car) (:e cdr) (:e consp) (:e booleanp))
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
