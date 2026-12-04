(in-package "SV")
(include-book "routed-fast-entry" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-product-m1" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "kv-pipeline" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

; The two attention MACs use native K/V address, bank and registered output paths.
; Other unselected cache contacts may be arbitrary for the selected product.
; EXT has the fields of ROUTED-FAST-ENTRY plus the prior rotary word at 13
; and unconstrained memory-port write data at ages zero and one (14 and 15).
(defun s14-product-certified-arguments-p (args pc)
 (if (endp args) t
   (let* ((arg (car args)) (bank (s14-read-bank arg)))
     (and (cond ((integerp arg) (signed-byte-p 64 arg))
                ((eq (car arg) :rom) (if (eq bank :rotary) (member-eq (cadr arg) '(:sin :cos))
                                        (and (eq bank :weights) (member-eq (cadr arg) acl2::*s14-trained-layout*))))
                ((member-eq bank '(:kc :vc))
                  (and (equal pc (if (eq bank :vc) 51 43))
                       (equal arg (list bank 'acl2::ell 'acl2::j '(acl2::kvcoord acl2::i acl2::k)))))
                (t (and (consp arg) (member-eq bank *s14-effect-banks*))))
          (s14-product-certified-arguments-p (cdr args) pc)))))
(defun s14-product-role-template (pc)
 (let* ((ins (nth pc *s14-pc-insns*)) (op (car ins)) (args (cddr ins)) (row (nth pc *s14-native-observer-roles*)))
  (implies (s14-routed-product-kind pc)
    (and (equal (car row) op) (equal (cadr row) (s14-delivery-roles args))
      (s14-product-certified-arguments-p args pc) (true-listp args)
      (equal (len args) (if (eq op :mul) 2 3))))))
(defun s14-product-role-prefix (n)
 (if (zp n) t (and (s14-product-role-template (1- n)) (s14-product-role-prefix (1- n)))))
(local (defthmd s14-product-role-prefix-all (s14-product-role-prefix 104)))
(local (defthmd s14-product-role-prefix-member
 (implies (and (natp n) (natp pc) (< pc n) (s14-product-role-prefix n)) (s14-product-role-template pc))
 :hints (("Goal" :induct (s14-product-role-prefix n) :in-theory (e/d (s14-product-role-prefix) (s14-product-role-template)))
         ("Subgoal *1/2" :cases ((equal pc (1- n)))))))
(defthmd s14-all-product-role-templates-have-exactly-the-original-m1-arguments
 (implies (and (natp pc) (< pc 104)) (s14-product-role-template pc))
 :hints (("Goal" :use (s14-product-role-prefix-all (:instance s14-product-role-prefix-member (n 104)))
           :in-theory (union-theories '((:e natp)) (theory 'minimal-theory)))))
(defun s14-product-native-rom-words (pc i j k ell pos storage ext)
 (let* ((token (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage))
        (pair (s14-issued-rom-addresses pc i j ell pos token)) (wa (car pair)) (ra (cadr pair))
        (saved (nth 9 ext)) (q (nth 10 ext)))
   (list (s14-two-weight-clocks-at-issue pc wa wa saved q)
         (s14-native-rotary-issue-word pc (nth 8 ext) ra saved q (nth 13 ext)))))

(defun s14-product-cache-return (valuep ell pos i j k d0 d1 cache)
 (m5d-cache-at-age valuep 1 ell pos i j k d1 (m5d-cache-at-age valuep 0 ell pos i j k d0 cache)))
(local (defthm s14-product-plane-word-width
 (implies (natp n) (unsigned-byte-p n (m5d-fetch-word n idx planes)))
 :hints (("Goal" :induct (m5d-fetch-word n idx planes) :in-theory (enable bitops::unsigned-byte-p** m5d-fetch-word)))))
(local (defthm s14-product-output-word-width
 (unsigned-byte-p 16 (car (m5d-bank-clock we re wa ra d q m)))
 :hints (("Goal" :use ((:instance s14-product-plane-word-width (n 16) (idx (loghead 14 ra)) (planes m)))
          :in-theory (e/d (m5d-bank-observe) (s14-product-plane-word-width))))))
(local (defthmd s14-product-cache-legal-state-step
 (implies (and (m5d-kv-statep cache) (m5d-pin-contract pins readp writep ra wa))
    (m5d-kv-statep (m5d-fitted-kv-clock pins d cache)))
 :hints (("Goal" :use ((:instance m5d-true-selector (sel (nth 0 cache))))
       :in-theory (e/d (m5d-kv-statep m5d-fitted-kv-clock m5d-pin-contract) (m5d-observe-read-port m5d-bank-clock s14-bit-next))))))
(local (defthmd s14-product-legal-cache-row-preserves-width
 (implies (and (m5d-cache-coordinate-p ell pos i j k) (unsigned-byte-p 7 age) (m5d-kv-statep cache))
  (m5d-kv-statep (m5d-cache-at-age valuep age ell pos i j k d cache)))
 :hints (("Goal" :use ((:instance m5d-actual-cache-contract (pc (if valuep 51 43)) (rst 1) (busy 1) (fault 0) (permit 1))
       (:instance s14-product-cache-legal-state-step
         (pins (m5d-actual-cache-pins valuep (if valuep 51 43) age ell pos i j k 1 1 0 1))
         (readp (equal age 0)) (writep nil) (ra (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k)) (wa (+ (* 4096 ell) (* 32 pos) i))))
     :in-theory (e/d (m5d-cache-at-age m5d-coordinate-p m5d-cache-coordinate-p m5d-reference-cache-cycle)
       (m5d-kv-statep m5d-fitted-kv-clock m5d-actual-cache-pins m5d-pin-contract logbit))
    :do-not-induct t))))
(local (defthm s14-product-signed-word-has-unique-wide-dsp-encoding
 (equal (equal (loghead 36 (logext 16 x)) (loghead 36 (logext 16 y))) (equal (logext 16 x) (logext 16 y)))
 :hints (("Goal" :use ((:instance bitops::cancel-loghead-under-logext (acl2::m 16) (acl2::n 36) (acl2::x (logext 16 x)))
                      (:instance bitops::cancel-loghead-under-logext (acl2::m 16) (acl2::n 36) (acl2::x (logext 16 y))))
        :in-theory (e/d () (bitops::cancel-loghead-under-logext logext loghead))))))
(local (defthmd s14-product-kv-returned-value
 (let* ((s (s14-product-cache-return valuep ell pos i j k d0 d1 cache))
        (at (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k)))
  (implies (and (m5d-cache-coordinate-p ell pos i j k) (m5d-kv-statep cache))
   (and (m5d-kv-statep s)
        (equal (logext 16 (m5d-selected-q s)) (logext 16 (m5d-read-plane-banks at cache))))))
 :hints (("Goal" :use ((:instance s14-product-legal-cache-row-preserves-width (age 0) (d d0))
             (:instance s14-product-legal-cache-row-preserves-width (age 1) (d d1) (cache (m5d-cache-at-age valuep 0 ell pos i j k d0 cache)))
             (:instance m5d-cache-addressed-word-on-multiplier-at-age-two (s cache))
             (:instance m5d-selected-kv-word-feeds-both-physical-multipliers (age 2) (busy 1) (fault 0) (permit 1) (rst 1)
              (sel (nth 0 (s14-product-cache-return valuep ell pos i j k d0 d1 cache)))
              (bank0 (nth 1 (s14-product-cache-return valuep ell pos i j k d0 d1 cache)))
              (bank1 (nth 2 (s14-product-cache-return valuep ell pos i j k d0 d1 cache)))))
   :in-theory (e/d (s14-product-cache-return m5d-kv-statep m5d-selected-q bitp)
       (m5d-mac-buses m5d-cache-at-age m5d-cache-coordinate-p m5d-read-plane-banks loghead logext unsigned-byte-p))
   :do-not-induct t))))

(defun s14-product-cache-contacts (state0 state1 unrelated)
 (list* (cons "kc-selected" (nth 0 state0)) (cons "kc0" (nth 1 state0)) (cons "kc1" (nth 2 state0))
        (cons "vc-selected" (nth 0 state1)) (cons "vc0" (nth 1 state1)) (cons "vc1" (nth 2 state1)) unrelated))
(defun s14-product-pre-edge-fields (pc i j k ell pos storage ext ks vs unrelated)
 (let* ((idx (s14-entry-indices i j k ell pos)) (rom-pair (s14-product-native-rom-words pc i j k ell pos storage ext))
        (k-out (s14-product-cache-return nil ell pos i j k (nth 14 ext) (nth 15 ext) ks))
        (v-out (s14-product-cache-return t ell pos i j k (nth 14 ext) (nth 15 ext) vs))
        (fields (cons (cons "rotary" (cadr rom-pair)) (s14-product-cache-contacts k-out v-out unrelated))))
   (s14-delivery-native-source-payload pc idx storage i 0 (car rom-pair) nil fields)))
(local (defthmd s14-product-source-common-cuts
 (let ((src (s14-delivery-native-source-payload pc idx storage i data w es
         (cons (cons "rotary" rotary) (s14-product-cache-contacts ks vs unrelated)))))
  (and (equal (s14-fast-role-value :rotary src) (logext 16 rotary))
    (equal (s14-fast-role-value :kc src) (logext 16 (if (equal (loghead 1 (nth 0 ks)) 1) (nth 2 ks) (nth 1 ks))))
    (equal (s14-fast-role-value :vc src) (logext 16 (if (equal (loghead 1 (nth 0 vs)) 1) (nth 2 vs) (nth 1 vs))))))
 :hints (("Goal" :in-theory (e/d (s14-delivery-native-source-payload s14-delivery-base-words s14-delivery-original-ordinary-words
             s14-product-cache-contacts s14-fast-role-value s14-role-name s14-native-fast-word-at-every-recorded-field-position
             s14-delivery-packed-field-layout)
         (s14-delivery-pack s14-actual-ordinary-source-edges s14-fast-source-word loghead logext))
    :do-not-induct t))))
(local (defthmd s14-product-signed-w10-and-rotary-native-returns
 (let ((pair (s14-product-native-rom-words pc i j k ell pos storage ext)))
  (and (signed-byte-p 10 (car pair)) (signed-byte-p 16 (cadr pair))))
 :hints (("Goal" :in-theory (e/d (s14-product-native-rom-words s14-two-weight-clocks-at-issue s14-routed-weight-fetch-edge
           s14-native-w10-return s14-native-rotary-issue-word)
         (s14-issued-rom-addresses s14-delivery-original-token s14-entry-indices s14-word-next s14-prom-plane-edge
          s14-immutable-native-pins s14-model-post-banks loghead logext logtail signed-byte-p)) :do-not-induct t))))
(local (defthmd s14-product-real-immutable-delivery
 (let* ((idx (s14-entry-indices i j k ell pos)) (token (s14-delivery-original-token pc idx storage))
        (rom (acl2::stories260k-fixed-rom)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token 0)
       (s14-delivery-native-ext-domain ext) (unsigned-byte-p 16 (nth 13 ext))
       (member-equal arg (cddr (nth pc *s14-pc-insns*))) (member-eq (s14-read-bank arg) '(:rotary :weights)))
   (equal (s14-fast-role-value (s14-read-bank arg) src) (acl2::tp-read (acl2::tp-address arg locals) ram rom tape))))
 :hints (("Goal" :cases ((equal (s14-read-bank arg) :weights))
      :use ((:instance s14-every-legal-m1-immutable-operand-is-the-word-on-the-actual-fitted-issue-clock
             (token (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage)) (arg0 0)
             (saved (nth 9 ext)) (payload (nth 10 ext)) (old (nth 13 ext)) (unrelated-weight-address (nth 8 ext)))
            s14-product-signed-w10-and-rotary-native-returns)
     :in-theory (e/d (s14-product-pre-edge-fields s14-product-native-rom-words s14-delivery-native-ext-domain
            s14-entry-locals s14-issued-rom-index s14-delivery-physical-source-slices-for-special-and-register-operands
            s14-product-source-common-cuts acl2::logext-identity)
         (s14-delivery-native-source-payload s14-product-cache-contacts s14-product-cache-return s14-delivery-original-token
          s14-in-address-domain s14-entry-indices s14-fast-role-value s14-actual-ordinary-source-edges s14-issued-rom-addresses
          s14-native-rotary-issue-word s14-two-weight-clocks-at-issue s14-read-bank acl2::tp-read acl2::tp-address
          acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) loghead logext signed-byte-p unsigned-byte-p)) :do-not-induct t))))

(defun s14-product-original-cache-match (arg i j k ell pos ext ks vs ram tape)
 (declare (ignore ext))
 (let* ((bank (s14-read-bank arg)) (cache (if (eq bank :vc) vs ks))
        (at (+ (* 4096 ell) (* 32 j) (* 8 (floor i 2)) k))
        (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom)))
   (or (not (member-eq bank '(:kc :vc)))
       (and (m5d-cache-coordinate-p ell pos i j k) (m5d-kv-statep cache)
            (equal (logext 16 (m5d-read-plane-banks at cache)) (acl2::tp-read (acl2::tp-address arg locals) ram rom tape))))))
(defun s14-product-all-original-cache-matches (args i j k ell pos ext ks vs ram tape)
 (if (endp args) t
  (and (s14-product-original-cache-match (car args) i j k ell pos ext ks vs ram tape)
       (s14-product-all-original-cache-matches (cdr args) i j k ell pos ext ks vs ram tape))))
(local (defthmd s14-product-cached-argument-routed-at-both-physical-banks
 (let* ((bank (s14-read-bank arg)) (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (and (member-eq bank '(:kc :vc)) (s14-product-original-cache-match arg i j k ell pos ext ks vs ram tape))
   (equal (s14-fast-role-value bank src) (acl2::tp-read (acl2::tp-address arg locals) ram rom tape))))
 :hints (("Goal" :cases ((equal (s14-read-bank arg) :kc))
    :use ((:instance s14-product-kv-returned-value (valuep nil) (d0 (nth 14 ext)) (d1 (nth 15 ext)) (cache ks))
          (:instance s14-product-kv-returned-value (valuep t) (d0 (nth 14 ext)) (d1 (nth 15 ext)) (cache vs)))
    :in-theory (e/d (s14-product-pre-edge-fields s14-product-source-common-cuts s14-product-original-cache-match
                       m5d-kv-statep m5d-selected-q bitp)
       (s14-delivery-native-source-payload s14-product-cache-contacts s14-product-cache-return s14-product-native-rom-words
        s14-read-bank s14-entry-indices s14-entry-locals s14-fast-role-value m5d-read-plane-banks m5d-cache-coordinate-p
        acl2::tp-read acl2::tp-address acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) loghead logext unsigned-byte-p))
     :do-not-induct t))))
(local (defthmd s14-product-base-argument-from-original-state
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (token (s14-delivery-original-token pc idx storage)) (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (unsigned-byte-p 9 i) (s14-in-address-domain pc i j k ell pos token 0)
       (member-equal arg (cddr (nth pc *s14-pc-insns*)))
       (or (signed-byte-p 64 arg) (and (consp arg) (not (eq (car arg) :rom)) (member-eq (s14-read-bank arg) (s14-delivery-ordinary-bank-set))))
       (s14-delivery-original-read-matches arg pc idx locals storage ram rom tape))
   (equal (s14-fast-role-value (s14-delivery-role arg) src) (s14-source-value arg locals ram rom tape))))
 :hints (("Goal" :cases ((integerp arg))
   :use ((:instance s14-delivery-ordinary-argument-from-its-original-cell
           (arg0 0) (rom (acl2::stories260k-fixed-rom)) (token (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage))
           (es nil) (data 0) (w (car (s14-product-native-rom-words pc i j k ell pos storage ext)))
           (unused (cons (cons "rotary" (cadr (s14-product-native-rom-words pc i j k ell pos storage ext)))
              (s14-product-cache-contacts (s14-product-cache-return nil ell pos i j k (nth 14 ext) (nth 15 ext) ks)
                    (s14-product-cache-return t ell pos i j k (nth 14 ext) (nth 15 ext) vs) unrelated))))
          (:instance s14-delivery-literal-or-counter-role (idx (s14-entry-indices i j k ell pos))
           (es nil) (data 0) (w (car (s14-product-native-rom-words pc i j k ell pos storage ext)))
           (unused (cons (cons "rotary" (cadr (s14-product-native-rom-words pc i j k ell pos storage ext)))
              (s14-product-cache-contacts (s14-product-cache-return nil ell pos i j k (nth 14 ext) (nth 15 ext) ks)
                    (s14-product-cache-return t ell pos i j k (nth 14 ext) (nth 15 ext) vs) unrelated)))))
  :in-theory (e/d (s14-product-pre-edge-fields s14-source-value)
       (s14-delivery-role s14-delivery-ordinary-bank-set s14-product-cache-return s14-product-native-rom-words s14-product-cache-contacts
        s14-delivery-native-source-payload s14-fast-role-value s14-read-bank s14-entry-indices s14-entry-locals s14-delivery-original-token
        s14-in-address-domain s14-delivery-original-read-matches acl2::tp-read acl2::tp-address acl2::tp-index
        acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom))) :do-not-induct t))))

(defun s14-product-issue-domain (pc i j k ell pos storage ext)
 (and (unsigned-byte-p 8 pc) (< pc 104) (unsigned-byte-p 9 i)
      (s14-in-address-domain pc i j k ell pos (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage) 0)
      (s14-delivery-native-ext-domain ext) (unsigned-byte-p 16 (nth 13 ext))))
(local (defthmd s14-product-one-arg
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (and (s14-product-issue-domain pc i j k ell pos storage ext)
      (member-equal arg (cddr (nth pc *s14-pc-insns*))) (s14-product-certified-arguments-p (list arg) pc)
      (s14-delivery-original-read-matches arg pc idx locals storage ram rom tape)
      (s14-product-original-cache-match arg i j k ell pos ext ks vs ram tape))
    (equal (s14-fast-role-value (s14-delivery-role arg) src) (s14-source-value arg locals ram rom tape))))
 :hints (("Goal" :cases ((integerp arg) (equal (car arg) :rom) (equal (s14-read-bank arg) :kc) (equal (s14-read-bank arg) :vc))
   :use (s14-product-base-argument-from-original-state s14-product-real-immutable-delivery s14-product-cached-argument-routed-at-both-physical-banks)
   :in-theory (e/d (s14-product-issue-domain s14-product-certified-arguments-p s14-delivery-ordinary-bank-set
             s14-delivery-role s14-source-value s14-read-bank)
       (s14-product-pre-edge-fields s14-fast-role-value s14-operand-expression s14-in-address-domain s14-delivery-original-token
        s14-entry-locals s14-entry-indices s14-delivery-native-ext-domain s14-delivery-original-read-matches s14-product-original-cache-match
        acl2::tp-read acl2::tp-index acl2::tp-address acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom))) :do-not-induct t))))
(local (defthmd s14-product-each-arg
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (and (s14-product-issue-domain pc i j k ell pos storage ext)
      (subsetp-equal args (cddr (nth pc *s14-pc-insns*))) (s14-product-certified-arguments-p args pc)
      (s14-delivery-original-reads-match args pc idx locals storage ram rom tape)
      (s14-product-all-original-cache-matches args i j k ell pos ext ks vs ram tape))
    (equal (s14-fast-role-values (s14-delivery-roles args) src) (s14-delivery-ref-values args locals ram rom tape))))
 :hints (("Goal" :induct (s14-delivery-roles args)
     :in-theory (union-theories (theory 'minimal-theory) '(s14-delivery-roles s14-fast-role-values s14-delivery-ref-values
        s14-product-certified-arguments-p s14-delivery-original-reads-match s14-product-all-original-cache-matches
        subsetp-equal member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr))))
     ("Subgoal *1/2" :use ((:instance s14-product-one-arg (arg (car args))))))))
(defun s14-product-original-state-p (pc i j k ell pos storage ext ks vs ram tape)
 (let ((args (cddr (nth pc *s14-pc-insns*))))
  (and (s14-product-issue-domain pc i j k ell pos storage ext) (s14-routed-product-kind pc)
       (s14-delivery-original-reads-match args pc (s14-entry-indices i j k ell pos) (s14-entry-locals i j k ell pos)
                                  storage ram (acl2::stories260k-fixed-rom) tape)
       (s14-product-all-original-cache-matches args i j k ell pos ext ks vs ram tape))))
(local (defthmd s14-product-each-role
 (let* ((args (cddr (nth pc *s14-pc-insns*))) (roles (cadr (nth pc *s14-native-observer-roles*)))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (s14-product-original-state-p pc i j k ell pos storage ext ks vs ram tape)
    (equal (s14-fast-role-values roles src)
           (s14-delivery-ref-values args (s14-entry-locals i j k ell pos) ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use (s14-all-product-role-templates-have-exactly-the-original-m1-arguments
               (:instance s14-product-each-arg (args (cddr (nth pc *s14-pc-insns*)))))
     :in-theory (e/d (s14-product-original-state-p s14-product-issue-domain s14-product-role-template)
       (s14-delivery-ref-values s14-delivery-roles s14-fast-role-values s14-product-pre-edge-fields s14-entry-locals
        s14-in-address-domain s14-delivery-original-token s14-delivery-native-ext-domain s14-entry-indices
        s14-product-certified-arguments-p s14-product-all-original-cache-matches s14-delivery-original-reads-match
        s14-routed-product-kind acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom))) :do-not-induct t))))

(local (defthm s14-selected-program-operand-is-integer
 (integerp (s14-source-value arg env ram rom tape))
 :hints (("Goal" :in-theory (e/d (s14-source-value acl2::tp-index) (acl2::tp-read acl2::tp-address))))))
(local (defthm s14-issue-program-counter-expression-is-integer
 (implies (not (consp arg)) (integerp (acl2::tp-index arg env))) :hints (("Goal" :use s14-selected-program-operand-is-integer :in-theory (union-theories (theory 'minimal-theory) '(s14-source-value))))))
(local (defthmd s14-product-reference-three
 (implies (and (true-listp args) (equal (len args) (if (eq op :mul) 2 3)))
  (let ((xs (s14-delivery-ref-values args locals ram rom tape)) (ys (acl2::tp-args args locals ram rom tape)))
    (equal (list (ifix (nth 0 xs)) (ifix (nth 1 xs)) (ifix (nth 2 xs)))
           (list (cadar ys) (cadadr ys) (if (eq op :mul) 0 (cadr (nth 2 ys)))))))
 :hints (("Goal" :cases ((eq op :mul) (consp args) (consp (cdr args)) (consp (cddr args)) (consp (cdddr args)))
      :expand ((s14-delivery-ref-values args locals ram rom tape) (s14-delivery-ref-values (cdr args) locals ram rom tape)
               (s14-delivery-ref-values (cddr args) locals ram rom tape) (acl2::tp-args args locals ram rom tape)
               (acl2::tp-args (cdr args) locals ram rom tape) (acl2::tp-args (cddr args) locals ram rom tape)
               (len args) (len (cdr args)) (len (cddr args)) (len (cdddr args)))
     :in-theory (e/d (s14-source-value) (acl2::tp-read acl2::tp-index acl2::tp-address)) :do-not-induct t))))
(defthm s14-all-34-native-product-operand-buses-are-from-the-original-stored-words
 (let* ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated)))
  (implies (s14-product-original-state-p pc i j k ell pos storage ext ks vs ram tape)
    (equal (s14-genuine-multiply-operands pc src)
           (s14-m1-multiply-source-words (list ins locals) ram (acl2::stories260k-fixed-rom) tape))))
 :hints (("Goal" :use (s14-product-each-role s14-all-product-role-templates-have-exactly-the-original-m1-arguments
               (:instance s14-product-reference-three (args (cddr (nth pc *s14-pc-insns*))) (op (car (nth pc *s14-pc-insns*)))
                (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))))
     :in-theory (e/d (s14-product-original-state-p s14-product-issue-domain s14-product-role-template
             s14-genuine-multiply-operands s14-m1-multiply-source-words)
       (s14-delivery-ref-values s14-delivery-roles s14-fast-role-values s14-product-pre-edge-fields s14-entry-locals
        s14-in-address-domain s14-delivery-original-token s14-delivery-native-ext-domain s14-entry-indices
        s14-product-certified-arguments-p s14-product-all-original-cache-matches s14-delivery-original-reads-match
        s14-routed-product-kind acl2::tp-args acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) nth ifix))
    :do-not-induct t)) :rule-classes nil)
(local (defthmd s14-product-packed-slot-has-declared-width
 (unsigned-byte-p acl2::*s14-fast-payload-width* (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated))
 :hints (("Goal" :in-theory (e/d (s14-product-pre-edge-fields s14-delivery-native-source-payload
         s14-delivery-full-physical-bus-is-integer-of-declared-width)
      (s14-delivery-pack s14-delivery-base-words s14-product-native-rom-words s14-product-cache-return
       s14-product-cache-contacts unsigned-byte-p))))))
(defthm s14-all-34-fitted-product-destinations-from-original-stored-words-and-m1-numeric-ranges
 (let* ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos))
        (decoded (list ins locals)) (rom (acl2::stories260k-fixed-rom))
        (src (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated))
        (pins (s14-genuine-multiply-issue-pins pc src))
        (native (s14-routed-multiply-through-writeback pc pins old acc previous-product mac changing)))
  (implies (and (s14-product-original-state-p pc i j k ell pos storage ext ks vs ram tape)
            (s14-mapped-multiply-operands-fit (s14-routed-product-kind pc) (s14-m1-multiply-source-words decoded ram rom tape))
            (integerp other-simple) (integerp other-quotient) (integerp other-root))
    (equal (s14-routed-result-bus pc other-simple (nth 3 native) other-quotient other-root)
           (loghead 64 (nth 3 (acl2::tp-transaction decoded ram rom tape))))))
 :hints (("Goal" :use (s14-all-34-native-product-operand-buses-are-from-the-original-stored-words
       s14-product-packed-slot-has-declared-width
       (:instance s14-real-m1-multiply-transaction-value-on-the-fitted-destination-data-bus
         (payload (s14-product-pre-edge-fields pc i j k ell pos storage ext ks vs unrelated))
         (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos))) (rom (acl2::stories260k-fixed-rom))))
     :in-theory (union-theories (theory 'minimal-theory)
       '(s14-product-original-state-p s14-product-issue-domain integer-range-p unsigned-byte-p natp car-cons cdr-cons))
     :do-not-induct t)) :rule-classes nil)
