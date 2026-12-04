(in-package "SV")
(include-book "routed-kv-read-origin" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-kv-response-pins" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reset-contact-bridge" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "ihs/quotient-remainder-lemmas" :dir :system))
(local (acl2::set-slow-alist-action nil))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

; Use the catalog entries that s14-active-physical-rows actually reports.
(defun s14-kv-observer-row (v bank)
  (nth (+ (if v 25 23) (nfix bank)) acl2::*s14-native-event-lanes*))

(local
 (defun s14-kv-observer-bus (v bank responsep n)
   (if (zp n)
       nil
     (append (s14-kv-observer-bus v bank responsep (1- n))
             (list (if responsep
                       (m5d-kv-do-pin v bank (1- n))
                     (m5d-kv-label-ra v (1- n))))))))

(local
 (defthmd s14-kv-observer-catalog-matches-each-fitted-bank
   (implies (and (booleanp v) (bitp bank))
     (let ((lane (s14-kv-observer-row v bank)))
       (and (equal (car lane) (if v :vc :kc))
            (equal (nth 1 lane) (* 16384 bank))
            (equal (nth 2 lane) (m5d-kv-read-pin v bank))
            (equal (nth 4 lane) (s14-kv-observer-bus v bank nil 14))
            (equal (nth 6 lane) (s14-kv-observer-bus v bank t 16))
            (equal (nth 8 lane) 1)
            (equal (len (nth 6 lane)) 16))))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
     :in-theory (union-theories '(booleanp bitp (:e equal) (:e s14-kv-observer-row)
                     (:e s14-kv-observer-bus) (:e m5d-kv-read-pin)
                     (:e nth) (:e car) (:e cdr) (:e len))
                   (theory 'minimal-theory))
     :do-not-induct t))))

(local
 (defun s14-kv-pin-vector (pins snapshot)
   (if (endp pins)
       0
     (4vec-concat 1 (svex-env-lookup (car pins) snapshot)
                  (s14-kv-pin-vector (cdr pins) snapshot)))))

(local
 (defthm s14-kv-pin-vector-is-a-four-valued-word
   (4vec-p (s14-kv-pin-vector pins snapshot))
   :hints (("Goal" :in-theory (enable s14-kv-pin-vector)))))

(local
 (defun s14-kv-one-bit-pins (pins snapshot)
   (if (endp pins)
       t
     (let ((raw (svex-env-lookup (car pins) snapshot)))
       (and (stringp (car pins)) (equal (4vec-concat 1 raw 0) raw)
            (s14-kv-one-bit-pins (cdr pins) snapshot))))))

(local
 (defthmd s14-kv-known-vector-keeps-the-low-bit-and-numeric-tail
   (let ((word (4vec-concat 1 bit rest)))
     (implies (and (4vec-p bit) (4vec-p rest) (natp word)
                   (equal (4vec-concat 1 bit 0) bit))
       (and (bitp bit) (natp rest) (equal word (+ bit (* 2 rest))))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative (w1 1) (w2 1) (a bit) (b rest) (c 0))
           (:instance 4vec-rsh-of-concat (sh 1) (w 1) (x bit) (y rest))
           (:instance acl2::integerp-mod (m bit) (n 2)))
     :in-theory (e/d (4vec-concat 4vec-rsh 4vec-shift-core 4vec->upper 4vec->lower
                 4vec 2vec 2vec-p 2vec->val bitp logapp loghead logtail)
                (4vec-concat-associative 4vec-rsh-of-concat))
     :do-not-induct t))))

(local
 (defthmd s14-kv-probe-packs-every-known-bit-in-wire-order
   (implies (and (svex-env-p snapshot) (s14-kv-one-bit-pins pins snapshot)
                 (natp (s14-kv-pin-vector pins snapshot)))
     (equal (s14-probe-word pins snapshot) (s14-kv-pin-vector pins snapshot)))
   :hints (("Goal" :induct (s14-kv-pin-vector pins snapshot)
     :in-theory (e/d (s14-probe-word s14-kv-pin-vector s14-kv-one-bit-pins)
                    (s14-probe-bit 4vec-concat svex-env-lookup)))
     ("Subgoal *1/2"
      :use ((:instance s14-kv-known-vector-keeps-the-low-bit-and-numeric-tail
             (bit (svex-env-lookup (car pins) snapshot))
             (rest (s14-kv-pin-vector (cdr pins) snapshot)))
            (:instance s14-reset-contact-is-real-probe-when-known (wire (car pins))))
      :in-theory (e/d (s14-kv-pin-vector s14-kv-one-bit-pins s14-probe-word
                       s14-reset-contact 4vec-p-of-svex-env-lookup
                       s14-kv-pin-vector-is-a-four-valued-word)
                      (s14-probe-bit 4vec-concat svex-env-lookup))))))

(local
 (defthmd s14-kv-concat-split-out-the-first-wire
   (implies (natp n)
     (equal (4vec-concat (1+ n) (4vec-concat 1 bit tail) high)
            (4vec-concat 1 bit (4vec-concat n tail high))))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative
              (w1 (1+ n)) (w2 1) (a bit) (b tail) (c high)))
     :in-theory (e/d (2vec-p 2vec->val 2vec natp 4vec 4vec->upper 4vec->lower)
                     (4vec-concat-associative 4vec-concat))
     :do-not-induct t))))

(local
 (defthmd s14-kv-pin-vector-append-single-bit
   (let ((raw (svex-env-lookup pin snapshot)))
     (equal (s14-kv-pin-vector (append pins (list pin)) snapshot)
            (4vec-concat (len pins) (s14-kv-pin-vector pins snapshot)
                         (4vec-concat 1 raw 0))))
   :hints (("Goal" :induct (len pins)
     :in-theory (e/d (s14-kv-pin-vector len 4vec-concat-of-0
                      s14-kv-concat-split-out-the-first-wire)
                    (4vec-concat svex-env-lookup 4vec-concat-associative))))))

(local
 (defthmd s14-kv-observer-bus-count
   (equal (len (s14-kv-observer-bus v bank responsep n)) (nfix n))
   :hints (("Goal" :induct (s14-kv-observer-bus v bank responsep n)
     :in-theory (enable s14-kv-observer-bus)))))

; The observer adds 16384 for the second depth bank, then decodes the
; address into layer / historical position / grouped-head lane.
(local
 (fgl::def-fgl-thm s14-kv-observer-physical-address-decodes-the-original-key
   (implies (and (booleanp v) (unsigned-byte-p 3 ell) (< ell 5)
                 (unsigned-byte-p 3 i) (unsigned-byte-p 7 j) (unsigned-byte-p 3 k))
     (and (natp (m5d-rkv-row ell i j k))
          (equal (s14-probe-address (if v :vc :kc)
                                   (+ (* 16384 (m5d-rkv-bank ell)) (m5d-rkv-row ell i j k)))
                 (list (if v :vc :kc) ell j (m5d-rkv-attention-lane i k)))))
   :rule-classes nil))

(local
 (defthm s14-kv-known-width-pins-compose-under-append
   (equal (s14-kv-one-bit-pins (append x y) snapshot)
          (and (s14-kv-one-bit-pins x snapshot) (s14-kv-one-bit-pins y snapshot)))
   :hints (("Goal" :induct (append x y)
     :in-theory (enable s14-kv-one-bit-pins)))))

(local
 (defthmd s14-kv-observed-bit-uses-the-original-ram-register-width
   (let ((word (4vec-concat 1 data 0)))
     (equal (4vec-concat 1 word 0) word))
   :hints (("Goal"
     :use ((:instance 4vec-concat-associative (w1 1) (w2 1) (a data) (b 0) (c 0)))
     :in-theory (union-theories '((:e 2vec-p) (:e 2vec->val) (:e <))
                            (theory 'minimal-theory))))))

(local
 (defthm s14-kv-observer-do-contact-is-a-string
   (stringp (m5d-kv-do-pin v bank plane))
   :hints (("Goal" :in-theory (enable m5d-kv-do-pin m5d-kv-contact-path)))))

(local
 (defthmd s14-kv-captured-response-bit-is-one-bit-wide
   (let ((bit (m5d-kv-raw-response-bit v bank plane physical)))
     (equal (4vec-concat 1 bit 0) bit))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-kv-raw-response-bit
                                 s14-kv-observed-bit-uses-the-original-ram-register-width)
                                (theory 'minimal-theory))))))

(local
 (defthmd s14-kv-response-vector-agrees-with-the-captured-register-word
   (b* ((wires (s14-kv-observer-bus v bank t n))
        (post (s14-public-native-post prior 1 rx)))
     (implies (and (booleanp v) (bitp bank) (bitp rx) (natp n) (<= n 16))
       (and (s14-kv-one-bit-pins wires post)
            (equal (s14-kv-pin-vector wires post)
                   (m5d-rkv-register-word v bank n (s14-public-native-high prior 1 rx))))))
   :hints (("Goal" :induct (s14-kv-observer-bus v bank t n)
     :in-theory (e/d (s14-kv-observer-bus s14-kv-observer-bus-count s14-kv-pin-vector-append-single-bit
                   m5d-rkv-register-word s14-kv-known-width-pins-compose-under-append)
                    (4vec-concat s14-machine-tables m5d-kv-do-pin s14-public-native-post
                     s14-public-native-high m5d-kv-raw-response-bit svex-env-lookup)))
     ("Subgoal *1/2"
      :use ((:instance s14-fit14-each-kv-response-pin-is-the-actual-captured-bit (plane (1- n)))
            (:instance s14-kv-captured-response-bit-is-one-bit-wide
                       (plane (1- n)) (physical (s14-public-native-high prior 1 rx))))
      :in-theory (e/d (s14-kv-one-bit-pins s14-kv-observer-do-contact-is-a-string
                  s14-kv-observer-bus s14-kv-observer-bus-count s14-kv-pin-vector-append-single-bit
                  m5d-rkv-register-word s14-kv-known-width-pins-compose-under-append)
               (s14-kv-pin-vector 4vec-concat s14-public-native-post s14-machine-tables
                s14-public-native-high m5d-kv-do-pin m5d-kv-raw-response-bit svex-env-lookup))
      :do-not '(generalize eliminate-destructors) :do-not-induct t))))

(local
 (defund s14-kv-pre-address-pin-has-its-fitted-width (v plane)
   (let* ((wire (m5d-kv-label-ra v plane))
          (form (m5d-kv-pre-pin wire)))
     (and (stringp wire) (svex-lookup wire (cadr (s14-machine-tables)))
          (equal (svex-rewrite-top (s14-public-limit-term 1 form)) form)))))

(local
 (defun s14-kv-pre-address-pins-have-fitted-width (v n)
   (if (zp n)
       t
     (and (s14-kv-pre-address-pin-has-its-fitted-width v (1- n))
          (s14-kv-pre-address-pins-have-fitted-width v (1- n))))))

(local
 (defthmd s14-kv-pre-address-width-check-includes-each-pin
   (implies (and (natp plane) (natp n) (< plane n)
                 (s14-kv-pre-address-pins-have-fitted-width v n))
     (s14-kv-pre-address-pin-has-its-fitted-width v plane))
   :hints (("Goal" :induct (s14-kv-pre-address-pins-have-fitted-width v n)
     :in-theory (enable s14-kv-pre-address-pins-have-fitted-width)))))

(local
 (defthmd s14-kv-pre-address-width-is-checked-for-both-buses
   (implies (and (booleanp v) (natp plane) (< plane 14))
     (s14-kv-pre-address-pin-has-its-fitted-width v plane))
   :hints (("Goal" :cases ((equal v t))
     :use ((:instance s14-kv-pre-address-width-check-includes-each-pin (n 14)))
     :in-theory (union-theories '(booleanp (:e equal) (:e natp)
                                   (:e s14-kv-pre-address-pins-have-fitted-width))
                   (theory 'minimal-theory))))))

(local
 (defthmd s14-kv-observer-limit-one-bit
   (equal (svex-eval (s14-public-limit-term 1 term) env) (4vec-concat 1 (svex-eval term env) 0))
   :hints (("Goal" :in-theory (enable svex-eval svexlist-eval svex-apply s14-public-limit-term)))))

(local
 (defthm s14-kv-observer-address-contact-is-a-string
   (stringp (m5d-kv-label-ra v plane))
   :hints (("Goal" :in-theory (enable m5d-kv-label-ra m5d-kv-contact-path m5d-kv-contact-bit)))))

(local
 (defthm s14-kv-observer-enable-contact-is-a-string
   (stringp (m5d-kv-read-pin v bank))
   :hints (("Goal" :in-theory (enable m5d-kv-read-pin m5d-kv-contact-path)))))

(local
 (defthmd s14-kv-address-pin-data-has-its-fitted-width
   (let* ((wire (m5d-kv-label-ra v plane))
          (raw (svex-env-lookup wire (m5d-kv-board-low prior rx))))
     (implies (and (booleanp v) (natp plane) (< plane 14))
       (and (stringp wire) (equal (4vec-concat 1 raw 0) raw))))
   :hints (("Goal"
     :use (s14-kv-pre-address-width-is-checked-for-both-buses
           (:instance m5d-kv-actual-probe-is-in-the-original-board-half-clock
             (name (m5d-kv-label-ra v plane)))
           (:instance s14-kv-observer-limit-one-bit
             (term (m5d-kv-pre-pin (m5d-kv-label-ra v plane)))
             (env (s14-public-native-base 1 rx prior))))
    :in-theory (union-theories '(s14-kv-pre-address-pin-has-its-fitted-width m5d-kv-board-low m5d-kv-probe-bit
                  s14-kv-observer-address-contact-is-a-string svex-rewrite-top-correct)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-address-vector-matches-the-fitted-address-bus
   (b* ((wires (s14-kv-observer-bus v bank nil n))
        (pre (m5d-kv-board-low prior rx)))
     (implies (and (booleanp v) (natp n) (<= n 14))
       (and (s14-kv-one-bit-pins wires pre)
            (equal (s14-kv-pin-vector wires pre) (m5d-rkv-original-read-address v n pre)))))
   :hints (("Goal" :induct (s14-kv-observer-bus v bank nil n)
     :in-theory (e/d (s14-kv-observer-bus s14-kv-observer-bus-count
                 s14-kv-pin-vector-append-single-bit m5d-rkv-original-read-address
                 s14-kv-known-width-pins-compose-under-append)
                 (4vec-concat m5d-kv-label-ra s14-machine-tables m5d-kv-board-low)))
     ("Subgoal *1/2"
      :use ((:instance s14-kv-address-pin-data-has-its-fitted-width (plane (1- n))))
      :in-theory (e/d (s14-kv-one-bit-pins s14-kv-observer-bus s14-kv-observer-bus-count
                  s14-kv-pin-vector-append-single-bit m5d-rkv-original-read-address
                  s14-kv-known-width-pins-compose-under-append)
               (s14-kv-pin-vector 4vec-concat m5d-kv-label-ra m5d-kv-board-low svex-env-lookup))
      :do-not '(generalize eliminate-destructors) :do-not-induct t))))

(local
 (defthmd s14-kv-probe-snapshots-are-fitted-environments
   (and (svex-env-p (m5d-kv-board-low prior rx))
        (svex-env-p (s14-public-native-post prior 1 rx)))
   :hints (("Goal"
     :in-theory (union-theories '(m5d-kv-board-low s14-public-native-post s14-native-observed-rise
                  s14-native-half-returns-environments mv-nth (:e mv-nth) (:e zp)
                  car-cons cdr-cons)
                (theory 'minimal-theory))))))

(local
 (defthmd s14-kv-captured-enable-is-the-observer-enable
   (let ((pre (m5d-kv-board-low prior rx)))
     (implies (and (booleanp v) (bitp bank)
                   (equal (svex-env-lookup (m5d-kv-read-pin v bank) pre) 1))
       (equal (s14-probe-bit (nth 2 (s14-kv-observer-row v bank)) pre) 1)))
   :hints (("Goal" :cases ((equal v t) (equal bank 0))
     :use (s14-kv-observer-catalog-matches-each-fitted-bank
           s14-kv-probe-snapshots-are-fitted-environments
           (:instance s14-reset-contact-is-real-probe-when-known
              (wire (m5d-kv-read-pin v bank)) (snapshot (m5d-kv-board-low prior rx))))
     :in-theory (union-theories '(s14-reset-contact s14-kv-observer-enable-contact-is-a-string
                   booleanp bitp (:e bitp) (:e equal)
                   (:e stringp) (:e m5d-kv-read-pin))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-observer-decodes-the-fitted-address-vector
   (let ((pre (m5d-kv-board-low prior rx)))
     (implies (and (booleanp v) (bitp bank) (natp row)
                   (equal (m5d-rkv-original-read-address v 14 pre) row))
       (equal (s14-lane-address (s14-kv-observer-row v bank) nil pre)
              (s14-probe-address (if v :vc :kc) (+ row (* 16384 bank))))))
   :hints (("Goal"
     :use (s14-kv-observer-catalog-matches-each-fitted-bank
           s14-kv-probe-snapshots-are-fitted-environments
           (:instance s14-kv-address-vector-matches-the-fitted-address-bus (n 14))
           (:instance s14-kv-probe-packs-every-known-bit-in-wire-order
             (pins (s14-kv-observer-bus v bank nil 14)) (snapshot (m5d-kv-board-low prior rx))))
     :in-theory (union-theories '(s14-lane-address natp bitp (:e equal) (:e nfix) (:e ifix)
                  (:e binary-*) (:e integerp) (:e <) acl2::commutativity-of-+)
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(local
 (defthmd s14-kv-encoded-word-is-a-natural
   (implies (natp width) (natp (loghead width value)))
   :hints (("Goal"
     :use ((:instance bitops::unsigned-byte-p-of-loghead
               (bitops::size width) (bitops::size1 width) (bitops::i value)))
     :in-theory (e/d (unsigned-byte-p) (loghead bitops::unsigned-byte-p-of-loghead))))))

(local
 (defthmd s14-kv-observer-decodes-the-signed-captured-word
   (let ((post (s14-public-native-post prior 1 rx)))
     (implies (and (booleanp v) (bitp bank) (bitp rx) (signed-byte-p 16 operand)
                   (equal (m5d-rkv-register-word v bank 16 (s14-public-native-high prior 1 rx))
                          (loghead 16 operand)))
       (equal (s14-lane-word (s14-kv-observer-row v bank) nil post) operand)))
   :hints (("Goal"
     :use (s14-kv-observer-catalog-matches-each-fitted-bank
           s14-kv-probe-snapshots-are-fitted-environments
           (:instance s14-kv-response-vector-agrees-with-the-captured-register-word (n 16))
           (:instance s14-kv-probe-packs-every-known-bit-in-wire-order
             (pins (s14-kv-observer-bus v bank t 16)) (snapshot (s14-public-native-post prior 1 rx)))
           (:instance s14-kv-encoded-word-is-a-natural (width 16) (value operand))
           (:instance bitops::cancel-loghead-under-logext
             (bitops::m 16) (bitops::n 16) (bitops::x operand)))
     :in-theory (union-theories '(s14-lane-word acl2::logext-identity natp posp (:t loghead)
                   (:e posp) (:e natp) (:e equal) (:e len) (:e integerp) (:e <) (:e nfix))
                (theory 'minimal-theory))
     :do-not '(preprocess) :do-not-induct t))))

(defthmd s14-fit14-observer-reports-the-original-kv-address-and-signed-operand
  (b* ((pc (if v 51 43))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (bank (m5d-rkv-bank ell))
       (lane (s14-kv-observer-row v bank))
       (pre (m5d-kv-board-low prior rx))
       (post (s14-public-native-post prior 1 rx))
       (tx (acl2::m5d-cursor-transaction pc i j k ell pos ram rom tape))
       (operand (cadr (nth 2 (cadr tx)))))
    (implies (and (booleanp v) (bitp rx)
                  (s14-native-legal-control-statep prior)
                  (s14-kv-depth-bits-known prior)
                  (s14-kv-shared-running-controls-known prior rx)
                  (m5d-rkv-reached prior rx cursor)
                  (m5d-rkv-valid-prefix (acl2::m5d-ordinal-at-clock cursor) prior ram)
                  (signed-byte-p 16 operand))
      (and (equal (s14-probe-bit (nth 2 lane) pre) 1)
           (equal (s14-lane-address lane nil pre) (car (nth 2 (cadr tx))))
           (equal (s14-lane-word lane nil post) operand))))
  :hints (("Goal"
    :use (s14-fit14-captures-the-original-attention-cache-operand
          (:instance m5d-rkv-active-mac-bounds (pc (if v 51 43)) (age 0))
          s14-kv-observer-physical-address-decodes-the-original-key
          (:instance s14-kv-captured-enable-is-the-observer-enable (bank (m5d-rkv-bank ell)))
          (:instance s14-kv-observer-decodes-the-fitted-address-vector
             (bank (m5d-rkv-bank ell)) (row (m5d-rkv-row ell i j k)))
          (:instance s14-kv-observer-decodes-the-signed-captured-word
             (bank (m5d-rkv-bank ell))
             (operand (cadr (nth 2 (cadr (acl2::m5d-cursor-transaction (if v 51 43)
                                         i j k ell pos ram rom tape)))))))
    :in-theory (union-theories '(m5d-rkv-reached m5d-rkv-bank bitp (:e bitp) (:e equal)
                 acl2::commutativity-of-+)
                (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
