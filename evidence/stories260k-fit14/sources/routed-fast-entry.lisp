(in-package "SV")
(include-book "routed-native-operand-pack" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "qualified-rom-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "lut-entry-operand" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "tape-storage" :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun s14-delivery-ref-values (args locals ram rom tape)
 (if (endp args) nil
   (cons (s14-source-value (car args) locals ram rom tape)
         (s14-delivery-ref-values (cdr args) locals ram rom tape))))
(local (defthmd s14-delivery-one-plain-argument
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-delivery-native-source-payload pc idx storage i data w es unused)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0)
     (unsigned-byte-p 9 i) (natp pos) (member-equal arg (cddr (nth pc *s14-pc-insns*)))
     (s14-delivery-plain-inputs-p (list arg))
     (s14-delivery-original-read-matches arg pc idx locals storage ram rom tape)
     (implies (equal arg '(:tape acl2::pos)) (equal (loghead 9 data) (acl2::tp-read (list :tape pos) ram rom tape))))
   (equal (s14-fast-role-value (s14-delivery-role arg) src) (s14-source-value arg locals ram rom tape))))
 :hints (("Goal" :cases ((integerp arg) (equal arg 'acl2::i) (equal arg '(:tape acl2::pos)))
    :use (s14-delivery-ordinary-argument-from-its-original-cell (:instance s14-delivery-literal-or-counter-role (idx (s14-entry-indices i j k ell pos)))
          (:instance s14-delivery-physical-source-slices-for-special-and-register-operands (idx (s14-entry-indices i j k ell pos)) (tape data)))
    :in-theory (e/d (s14-delivery-plain-inputs-p s14-delivery-ordinary-bank-set s14-source-value s14-delivery-role s14-read-bank
                  s14-entry-locals acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
      (s14-fast-role-value s14-delivery-native-source-payload s14-operand-expression s14-in-address-domain s14-delivery-original-read-matches
       acl2::tp-read loghead)) :do-not-induct t))))
(local (defthmd s14-delivery-all-plain-arguments
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-delivery-native-source-payload pc idx storage i data w es unused)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (s14-in-address-domain pc i j k ell pos token arg0)
     (unsigned-byte-p 9 i) (natp pos) (subsetp-equal args (cddr (nth pc *s14-pc-insns*)))
     (s14-delivery-plain-inputs-p args)
     (s14-delivery-original-reads-match args pc idx locals storage ram rom tape)
     (implies (member-equal '(:tape acl2::pos) args) (equal (loghead 9 data) (acl2::tp-read (list :tape pos) ram rom tape))))
   (equal (s14-fast-role-values (s14-delivery-roles args) src) (s14-delivery-ref-values args locals ram rom tape))))
 :hints (("Goal" :induct (s14-delivery-roles args)
    :in-theory (union-theories (theory 'minimal-theory)
       '(s14-delivery-roles s14-fast-role-values s14-delivery-ref-values s14-delivery-plain-inputs-p
         s14-delivery-original-reads-match subsetp-equal member-equal car-cons cdr-cons (:e consp) (:e car) (:e cdr))))
       ("Subgoal *1/2" :use ((:instance s14-delivery-one-plain-argument (arg (car args))))))))
(local (in-theory (disable acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) exp-words (exp-words))))
; The previous observer and enable theorems supply re0=1 and re1=0 at
; the tape COPY. The held read returns the pre-edge addressed word even
; when either rising edge performs a simultaneous write.
(defun s14-delivery-two-tape-edges (pos old ram we0 slot0 data0 we1 slot1 data1)
 (let* ((first (s14-tape-vendor-edge we0 1 slot0 pos data0 old ram))
        (next (s14-tape-vendor-edge we1 0 slot1 pos data1 (car first) (cadr first))))
  (car next)))
(defthmd s14-delivery-actual-tape-output-is-the-original-addressed-slot
 (implies (and (unsigned-byte-p 7 pos) (unsigned-byte-p 9 old) (integerp ram) (bitp we0) (bitp we1)
               (unsigned-byte-p 8 slot0) (unsigned-byte-p 8 slot1) (unsigned-byte-p 9 data0) (unsigned-byte-p 9 data1))
  (equal (s14-delivery-two-tape-edges pos old ram we0 slot0 data0 we1 slot1 data1) (s14-tape-word pos ram)))
 :hints (("Goal" :use ((:instance s14-physical-tape-rising-edge-and-every-storage-bit (we we0) (re 1) (slot slot0) (d data0) (i 0))
        (:instance s14-tape-stored-integer (we we0) (re 1) (slot slot0) (d data0))
        (:instance s14-physical-tape-rising-edge-and-every-storage-bit (we we1) (re 0) (slot slot1) (d data1) (i 0)
           (old (s14-tape-word pos ram)) (ram (cadr (s14-tape-vendor-edge we0 1 slot0 pos data0 old ram)))))
        :in-theory (e/d (s14-delivery-two-tape-edges s14-tape-word) (s14-tape-vendor-edge loghead logtail unsigned-byte-p)))))
(defun s14-delivery-exp-state (a low old-end)
 (let* ((first (s14-native-exp-clock 1 1 0 1 1 a low old-end)) (en (nth 2 first)))
  (list (if (equal en 1) (loghead 31 (s14-prom-plane-edge 4 (nth 4 first) *s14-exp-prom-images* en low)) low)
        (if (equal (car first) 1) (nth 1 first) old-end))))
(local (defthmd s14-delivery-exp-state-implements-the-qualified-return
 (implies (and (unsigned-byte-p 64 a) (unsigned-byte-p 31 low) (bitp old-end))
  (let* ((s (s14-delivery-exp-state a low old-end)) (out (s14-native-exp-two-edges a low old-end 1)))
   (and (unsigned-byte-p 31 (car s)) (bitp (cadr s))
     (implies (equal (cadr s) 0) (and (< 0 (car s)) (<= (car s) 1073741824)))
     (equal (if (equal (cadr s) 1) 121 (car s)) (nth 2 out)))))
 :hints (("Goal" :cases ((equal (s14-exp-index-of a) 4096))
       :use (s14-exp-index-bounds (:instance s14-exp-low-index (i (s14-exp-index-of a)))
             (:instance s14-exp-legal-model-word (i (s14-exp-index-of a)))
             (:instance s14-native-exp-issue-carries-selected-m2-word (permit 1)) s14-exp-endpoint-121)
  :in-theory (e/d (s14-delivery-exp-state s14-exp-routed-pin-spec s14-native-low-port-rewrite acl2::loghead-identity bitp)
        (s14-native-exp-clock s14-native-exp-two-edges s14-exp-index-of unsigned-byte-p loghead s14-prom-plane-edge exp-words (exp-words)))
  :do-not-induct t))))
(local (defthm s14-delivery-nth-reads
 (equal (nth n (s14-delivery-ref-values xs locals ram rom tape)) (cadr (nth n (acl2::tp-args xs locals ram rom tape))))
 :hints (("Goal" :induct (nth n xs) :expand ((s14-delivery-ref-values xs locals ram rom tape) (acl2::tp-args xs locals ram rom tape))
    :in-theory (e/d (s14-delivery-ref-values s14-source-value acl2::tp-args nth)
     (acl2::tp-address acl2::tp-read acl2::tp-index))))))
(local (defthm s14-delivery-role-values-append
 (equal (s14-fast-role-values (append a b) payload) (append (s14-fast-role-values a payload) (s14-fast-role-values b payload)))
 :hints (("Goal" :induct (append a b) :in-theory (e/d (s14-fast-role-values) (s14-fast-role-value))))))
(defun s14-delivery-original-a (storage)
 (loghead 64 (car (cdr (assoc-eq :a storage)))))
(defun s14-delivery-original-token (pc idx storage)
 (loghead 9 (s14-actual-ordinary-source-edges :token pc idx (cdr (assoc-eq :token storage)))))
(defun s14-delivery-native-weight (pc i j ell pos token old-address saved image)
 (let ((wa (car (s14-issued-rom-addresses pc i j ell pos token))))
  (s14-two-weight-clocks-at-issue pc old-address wa saved image)))
(defun s14-delivery-native-lut (pc storage low old-end)
 (s14-delivery-exp-state (s14-lut-entry-a pc (s14-delivery-original-a storage) (cadr (cdr (assoc-eq :a storage)))) low old-end))
; EXT records prior native fields in order. Entries 0/1 hold the old tape
; output and packed tape RAM. Entries 2..7 are WE, write address and write
; data for each edge. Entries 8..10 hold the prior weight address, bank and
; return data. Entries 11/12 hold the prior EXP low word and endpoint latch.
; Reads use the fitted age-0/age-1 schedule for the three selected sites.
(defun s14-delivery-pre-specials (pc i j k ell pos storage ext)
 (let* ((idx (s14-entry-indices i j k ell pos))
        (token (s14-delivery-original-token pc idx storage)))
  (list (s14-delivery-two-tape-edges pos (nth 0 ext) (nth 1 ext) (nth 2 ext) (nth 3 ext) (nth 4 ext) (nth 5 ext) (nth 6 ext) (nth 7 ext))
        (s14-delivery-native-weight pc i j ell pos token (nth 8 ext) (nth 9 ext) (nth 10 ext))
        (s14-delivery-native-lut pc storage (nth 11 ext) (nth 12 ext)))))
(defun s14-delivery-native-ext-domain (ext)
 (and (unsigned-byte-p 9 (nth 0 ext)) (integerp (nth 1 ext)) (bitp (nth 2 ext)) (unsigned-byte-p 8 (nth 3 ext))
      (unsigned-byte-p 9 (nth 4 ext)) (bitp (nth 5 ext)) (unsigned-byte-p 8 (nth 6 ext)) (unsigned-byte-p 9 (nth 7 ext))
      (unsigned-byte-p 18 (nth 8 ext)) (unsigned-byte-p 4 (nth 9 ext)) (unsigned-byte-p 160 (nth 10 ext))
      (unsigned-byte-p 31 (nth 11 ext)) (bitp (nth 12 ext))))
(defun s14-delivery-native-packed-slot (pc i j k ell pos storage ext unrelated)
 (let ((values (s14-delivery-pre-specials pc i j k ell pos storage ext)))
  (s14-delivery-native-source-payload pc (s14-entry-indices i j k ell pos) storage i (car values) (cadr values) (caddr values) unrelated)))
(defthmd s14-delivery-full-physical-bus-is-integer-of-declared-width
 (unsigned-byte-p acl2::*s14-fast-payload-width* (s14-delivery-pack values))
 :hints (("Goal" :in-theory (e/d (s14-delivery-pack s14-delivery-packed-field-layout s14-delivery-pack-bits bitops::unsigned-byte-p-of-logapp)
             (unsigned-byte-p logapp assoc-equal)) :do-not-induct t)))
(local (defthmd s14-delivery-first-special-is-an-original-tape-read
 (implies (and (unsigned-byte-p 7 pos) (s14-delivery-native-ext-domain ext))
   (equal (loghead 9 (car (s14-delivery-pre-specials pc i j k ell pos storage ext)))
          (s14-tape-word pos (nth 1 ext))))
 :hints (("Goal" :use ((:instance s14-delivery-actual-tape-output-is-the-original-addressed-slot
             (old (nth 0 ext)) (ram (nth 1 ext)) (we0 (nth 2 ext)) (slot0 (nth 3 ext)) (data0 (nth 4 ext))
             (we1 (nth 5 ext)) (slot1 (nth 6 ext)) (data1 (nth 7 ext))))
    :in-theory (e/d (s14-delivery-pre-specials s14-delivery-native-ext-domain s14-tape-word)
              (s14-delivery-two-tape-edges s14-delivery-native-weight s14-delivery-native-lut s14-delivery-original-token
               loghead logtail unsigned-byte-p)) :do-not-induct t))))
(local (defthmd s14-delivery-matched-lookup-token-is-the-original-token
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)) (tok (acl2::tp-read '(:token) ram rom tape)))
  (implies (and (unsigned-byte-p 9 tok) (s14-in-address-domain 1 i j k ell pos any arg0)
    (s14-delivery-original-reads-match (cddr (nth 1 *s14-pc-insns*)) 1 idx locals storage ram rom tape))
   (equal (s14-delivery-original-token 1 idx storage) tok)))
 :hints (("Goal" :use ((:instance s14-native-ordinary-fetch-to-issue-clock-equals-m1-from-the-entering-storage-cell
        (arg '(:token)) (pc 1) (token any) (storage (cdr (assoc-eq :token storage)))))
   :in-theory (e/d (s14-delivery-original-token s14-delivery-original-reads-match s14-delivery-original-read-matches s14-read-bank
          acl2::tp-address acl2::tp-indices acl2::loghead-identity)
    (s14-matching-ordinary-entry s14-actual-ordinary-source-edges s14-entry-locals s14-entry-indices s14-in-address-domain
      acl2::tp-read loghead unsigned-byte-p)) :do-not-induct t))))
(local (defthmd s14-delivery-second-special-is-original-trained-embedding
 (let* ((rom (acl2::stories260k-fixed-rom)) (idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos))
        (native-token (s14-delivery-original-token 1 idx storage)) (logical-token (acl2::tp-read '(:token) ram rom tape)))
  (implies (and (unsigned-byte-p 9 logical-token) (s14-in-address-domain 1 i j k ell pos native-token arg0)
    (s14-delivery-native-ext-domain ext)
    (s14-delivery-original-reads-match (cddr (nth 1 *s14-pc-insns*)) 1 idx locals storage ram rom tape))
   (equal (logext 10 (cadr (s14-delivery-pre-specials 1 i j k ell pos storage ext)))
          (acl2::tp-read (list :rom :emb 0 logical-token i) ram rom tape))))
 :hints (("Goal" :use ((:instance s14-delivery-matched-lookup-token-is-the-original-token
          (any (s14-delivery-original-token 1 (s14-entry-indices i j k ell pos) storage)) (rom (acl2::stories260k-fixed-rom)))
       (:instance s14-every-legal-m1-immutable-operand-is-the-word-on-the-actual-fitted-issue-clock
           (pc 1) (token (s14-delivery-original-token 1 (s14-entry-indices i j k ell pos) storage)) (arg nil)
           (previous-address (nth 8 ext)) (saved (nth 9 ext)) (payload (nth 10 ext)))
       (:instance acl2::s14-m1-fixed-weight-and-rotary-read-have-their-signed-widths
         (acl2::ram ram) (acl2::tape tape) (acl2::w :emb) (acl2::ell 0) (acl2::r (acl2::tp-read '(:token) ram (acl2::stories260k-fixed-rom) tape)) (acl2::j i)))
    :in-theory (e/d (s14-delivery-pre-specials s14-delivery-native-weight s14-delivery-native-ext-domain acl2::logext-identity)
      (s14-delivery-original-token s14-entry-indices s14-entry-locals s14-in-address-domain s14-delivery-original-reads-match
       s14-delivery-native-lut s14-delivery-two-tape-edges s14-two-weight-clocks-at-issue s14-issued-rom-addresses
       acl2::tp-read acl2::tp-address acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) unsigned-byte-p signed-byte-p logext))
   :do-not-induct t))))
(local (defthmd s14-delivery-a-cell-matches-its-word
 (let ((locals (s14-entry-locals i j k ell pos)) (idx (s14-entry-indices i j k ell pos)))
  (implies (and (or (equal pc 48) (equal pc 76))
     (s14-delivery-original-reads-match (cddr (nth pc *s14-pc-insns*)) pc idx locals storage ram rom tape))
   (equal (logext 64 (s14-delivery-original-a storage)) (acl2::tp-read '(:a) ram rom tape))))
 :hints (("Goal" :cases ((equal pc 48))
   :use ((:instance bitops::cancel-loghead-under-logext (acl2::m 64) (acl2::n 64) (acl2::x (acl2::tp-read '(:a) ram rom tape))))
   :in-theory (e/d (s14-delivery-original-a s14-delivery-original-reads-match s14-delivery-original-read-matches
       s14-matching-ordinary-entry s14-read-bank acl2::tp-address acl2::tp-indices acl2::logext-identity)
      (s14-actual-ordinary-source-edges s14-read-scratch-address s14-written-scratch-address s14-entry-indices s14-entry-locals
       acl2::tp-read loghead logext signed-byte-p bitops::cancel-loghead-under-logext)) :do-not-induct t))))
(local (defthmd s14-delivery-actual-exp-words-before-selection
 (let* ((idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (a (acl2::tp-read '(:a) ram rom tape)) (native (s14-delivery-native-lut pc storage (nth 11 ext) (nth 12 ext)))
        (low (car native)) (end (cadr native)))
  (implies (and (or (equal pc 48) (equal pc 76)) (s14-delivery-native-ext-domain ext)
      (s14-delivery-original-reads-match (cddr (nth pc *s14-pc-insns*)) pc idx locals storage ram rom tape))
   (and (unsigned-byte-p 31 low) (bitp end)
     (implies (equal end 0) (and (< 0 low) (<= low 1073741824)))
     (equal (if (equal end 1) 121 low) (acl2::tp-read (list :rom :exp 0 0 (max 0 (min 4096 a))) ram rom tape)))))
 :hints (("Goal" :use (
    (:instance s14-delivery-a-cell-matches-its-word (rom (acl2::stories260k-fixed-rom)))
    (:instance s14-two-lut-sites-read-the-fitted-a-register-on-the-initial-fetch (cell (s14-delivery-original-a storage))
              (old (cadr (cdr (assoc-eq :a storage)))))
    (:instance s14-delivery-exp-state-implements-the-qualified-return
       (a (s14-lut-entry-a pc (s14-delivery-original-a storage) (cadr (cdr (assoc-eq :a storage))))) (low (nth 11 ext)) (old-end (nth 12 ext)))
    (:instance s14-both-native-lut-issues-deliver-the-m1-result-from-the-original-a-cell (cell (s14-delivery-original-a storage))
       (stale-a (cadr (cdr (assoc-eq :a storage)))) (low (nth 11 ext)) (old-end (nth 12 ext)) (permit 1)
       (locals (s14-entry-locals i j k ell pos)))
    (:instance s14-lut-transaction-retirement-payload-of-the-selected-a-cell (rom (acl2::stories260k-fixed-rom))
       (locals (s14-entry-locals i j k ell pos))))
   :in-theory (e/d (s14-delivery-native-lut s14-delivery-original-a s14-delivery-native-ext-domain)
    (s14-lut-entry-a s14-delivery-exp-state s14-native-exp-two-edges acl2::tp-read acl2::tp-transaction
     acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) s14-entry-indices s14-entry-locals
     s14-delivery-original-reads-match logext loghead unsigned-byte-p bitp)) :do-not-induct t))))
; The original state relation compares stored bits only at demanded logical words.
(defun s14-delivery-original-state-p (pc i j k ell pos storage ext ram tape)
 (let* ((args (cddr (nth pc *s14-pc-insns*))) (rom (acl2::stories260k-fixed-rom))
        (idx (s14-entry-indices i j k ell pos)) (locals (s14-entry-locals i j k ell pos)))
  (and (s14-delivery-original-reads-match args pc idx locals storage ram rom tape)
       (implies (equal pc 0) (equal (s14-tape-word pos (nth 1 ext)) (acl2::tp-read (list :tape pos) ram rom tape)))
       (implies (equal pc 1) (unsigned-byte-p 9 (acl2::tp-read '(:token) ram rom tape))))))
(local (defthmd s14-delivery-actual-base-roles-agree-at-all-fifty-sites
 (let* ((args (cddr (nth pc *s14-pc-insns*))) (idx (s14-entry-indices i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (locals (s14-entry-locals i j k ell pos)) (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (and (unsigned-byte-p 8 pc) (< pc 104) (s14-simple-pc-p pc) (unsigned-byte-p 9 i) (unsigned-byte-p 7 pos)
      (s14-in-address-domain pc i j k ell pos (s14-delivery-original-token pc idx storage) arg0)
      (s14-delivery-native-ext-domain ext) (s14-delivery-original-state-p pc i j k ell pos storage ext ram tape))
    (equal (s14-fast-role-values (s14-delivery-roles args) src) (s14-delivery-ref-values args locals ram rom tape))))
 :hints (("Goal" :use (s14-delivery-all-fast-sites-have-the-actual-ordered-operand-roles
      s14-delivery-first-special-is-an-original-tape-read
      (:instance s14-delivery-all-plain-arguments (args (cddr (nth pc *s14-pc-insns*))) (unused unrelated) (rom (acl2::stories260k-fixed-rom))
       (token (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage))
       (data (car (s14-delivery-pre-specials pc i j k ell pos storage ext)))
       (w (cadr (s14-delivery-pre-specials pc i j k ell pos storage ext)))
       (es (caddr (s14-delivery-pre-specials pc i j k ell pos storage ext)))))
    :in-theory (e/d (s14-delivery-site-description s14-delivery-native-packed-slot s14-delivery-original-state-p)
     (s14-delivery-pre-specials s14-delivery-original-reads-match s14-delivery-native-source-payload
      s14-delivery-native-ext-domain s14-in-address-domain s14-simple-pc-p s14-delivery-plain-inputs-p
      s14-delivery-program-roles s14-delivery-roles s14-delivery-ref-values s14-fast-role-values
      s14-entry-indices s14-entry-locals s14-delivery-original-token s14-tape-word acl2::tp-read
      acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) loghead)) :do-not-induct t))))
(defthmd s14-delivery-native-packed-slot-width
 (unsigned-byte-p acl2::*s14-fast-payload-width* (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated))
 :hints (("Goal" :in-theory (e/d (s14-delivery-native-packed-slot s14-delivery-native-source-payload
          s14-delivery-full-physical-bus-is-integer-of-declared-width)
          (s14-delivery-pack s14-delivery-base-words s14-delivery-pre-specials unsigned-byte-p)))))
(local (defthmd s14-delivery-pack-embed-word
 (let* ((idx (s14-entry-indices i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (tok (acl2::tp-read '(:token) ram rom tape)) (src (s14-delivery-native-packed-slot 1 i j k ell pos storage ext unrelated)))
  (implies (and (s14-in-address-domain 1 i j k ell pos (s14-delivery-original-token 1 idx storage) arg0)
      (s14-delivery-native-ext-domain ext) (s14-delivery-original-state-p 1 i j k ell pos storage ext ram tape))
   (equal (s14-fast-role-value :weights src) (acl2::tp-read (list :rom :emb 0 tok i) ram rom tape))))
 :hints (("Goal" :use (s14-delivery-second-special-is-original-trained-embedding)
   :in-theory (e/d (s14-delivery-native-packed-slot s14-delivery-original-state-p
                   s14-delivery-physical-source-slices-for-special-and-register-operands)
      (s14-delivery-pre-specials s14-delivery-native-source-payload s14-delivery-original-reads-match s14-delivery-original-token
       s14-delivery-native-ext-domain s14-entry-indices s14-entry-locals s14-in-address-domain
       s14-fast-role-value acl2::tp-read acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) logext))
  :do-not-induct t))))
(local (defthmd s14-delivery-pack-lut-words
 (let* ((rom (acl2::stories260k-fixed-rom)) (a (acl2::tp-read '(:a) ram rom tape)) (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (and (or (equal pc 48) (equal pc 76)) (s14-delivery-native-ext-domain ext)
       (s14-delivery-original-state-p pc i j k ell pos storage ext ram tape))
    (and (equal (s14-fast-role-value :exp src) (acl2::tp-read (list :rom :exp 0 0 (max 0 (min 4096 a))) ram rom tape))
         (s14-physical-issue-source-domain pc src))))
 :hints (("Goal" :use s14-delivery-actual-exp-words-before-selection
    :in-theory (e/d (s14-delivery-native-packed-slot s14-delivery-pre-specials s14-delivery-original-state-p
                     s14-physical-issue-source-domain s14-delivery-physical-source-slices-for-special-and-register-operands acl2::loghead-identity bitp)
       (s14-delivery-native-weight s14-delivery-native-lut s14-delivery-two-tape-edges s14-delivery-native-source-payload
        s14-delivery-original-reads-match s14-delivery-native-ext-domain s14-entry-indices s14-entry-locals s14-delivery-original-token
        s14-fast-role-value s14-fast-source-word acl2::tp-read acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) loghead unsigned-byte-p))
   :do-not-induct t))))
(defun s14-delivery-live-site-p (pc i j k ell pos storage ext ram tape)
 (and (unsigned-byte-p 8 pc) (< pc 104) (s14-simple-pc-p pc) (unsigned-byte-p 9 i) (unsigned-byte-p 7 pos)
      (s14-in-address-domain pc i j k ell pos (s14-delivery-original-token pc (s14-entry-indices i j k ell pos) storage) 0)
      (s14-delivery-native-ext-domain ext) (s14-delivery-original-state-p pc i j k ell pos storage ext ram tape)))
(local (defthmd s14-delivery-base-roles
 (implies (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape)
  (equal (s14-fast-role-values (s14-delivery-roles (cddr (nth pc *s14-pc-insns*)))
                    (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated))
         (s14-delivery-ref-values (cddr (nth pc *s14-pc-insns*)) (s14-entry-locals i j k ell pos) ram (acl2::stories260k-fixed-rom) tape)))
 :hints (("Goal" :use ((:instance s14-delivery-actual-base-roles-agree-at-all-fifty-sites (arg0 0)))
     :in-theory (union-theories '(s14-delivery-live-site-p) (theory 'minimal-theory))))))
(local (defthm s14-delivery-first-arg-value
 (equal (cadr (nth 0 xs)) (cadr (car xs))) :hints (("Goal" :in-theory (enable nth)))))
(local (defthm s14-delivery-second-arg-value
 (equal (cadr (nth 1 xs)) (cadr (cadr xs))) :hints (("Goal" :in-theory (enable nth)))))
(local (defthmd s14-delivery-generic-plain-result
 (let ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos)) (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (and (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape)
       (not (eq (car ins) :embed)) (not (eq (car ins) :lut)))
     (and (s14-physical-issue-source-domain pc src)
       (equal (s14-simple-physical-words pc src) (s14-simple-m1-transaction-reads (list ins locals) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :use (s14-delivery-base-roles s14-delivery-all-fast-sites-have-the-actual-ordered-operand-roles)
     :in-theory (e/d (s14-delivery-site-description s14-delivery-program-roles s14-delivery-live-site-p
              s14-simple-physical-words s14-simple-four-words s14-simple-m1-transaction-reads s14-physical-issue-source-domain)
        (s14-fast-role-values s14-delivery-native-packed-slot s14-entry-locals s14-entry-indices
        s14-delivery-roles s14-delivery-ref-values s14-delivery-original-state-p s14-delivery-original-token
        s14-simple-pc-p s14-in-address-domain s14-delivery-native-ext-domain s14-delivery-plain-inputs-p
        s14-fast-source-word acl2::tp-args acl2::tp-read acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom) nth))
     :do-not-induct t))))
(local (defthmd s14-delivery-static-extra-tail
 (implies (or (equal pc 1) (equal pc 48) (equal pc 76))
  (equal (s14-fast-role-values (cadr (nth pc *s14-native-observer-roles*)) src)
         (append (s14-fast-role-values (s14-delivery-roles (cddr (nth pc *s14-pc-insns*))) src)
                 (list (s14-fast-role-value (if (equal pc 1) :weights :exp) src)))))
 :hints (("Goal" :cases ((equal pc 1) (equal pc 48))
   :in-theory (e/d (s14-fast-role-values s14-delivery-roles s14-delivery-role) (s14-fast-role-value))))))
(local (defthmd s14-delivery-extra-roles-on-three-sites
 (let* ((ins (nth pc *s14-pc-insns*)) (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated))
        (locals (s14-entry-locals i j k ell pos)) (rom (acl2::stories260k-fixed-rom))
        (values (s14-delivery-ref-values (cddr ins) locals ram rom tape)))
  (implies (and (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape) (member-eq (car ins) '(:embed :lut)))
    (equal (s14-simple-physical-words pc src)
      (s14-simple-four-words (append values (list (s14-fast-role-value (if (eq (car ins) :embed) :weights :exp) src)))))))
 :hints (("Goal" :use (s14-delivery-base-roles s14-delivery-all-fast-sites-have-the-actual-ordered-operand-roles (:instance s14-delivery-static-extra-tail (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated))))
     :in-theory (e/d (s14-simple-physical-words s14-delivery-site-description s14-delivery-program-roles s14-delivery-live-site-p s14-delivery-role-values-append)
       (s14-delivery-ref-values s14-delivery-roles s14-fast-role-values s14-fast-role-value s14-simple-four-words
        s14-simple-pc-p s14-delivery-plain-inputs-p s14-in-address-domain s14-delivery-original-state-p s14-delivery-native-packed-slot
        s14-delivery-native-ext-domain s14-entry-locals s14-entry-indices s14-delivery-original-token acl2::tp-read acl2::tp-args
        acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom)))
    :expand ((:free (src) (s14-fast-role-values '(:weights) src)) (:free (src) (s14-fast-role-values '(:exp) src))
             (:free (src) (s14-fast-role-values nil src))) :do-not-induct t))))
(local (defthmd s14-delivery-embedding-and-lut-actual-four-words
 (let ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos)) (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (and (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape) (or (equal pc 1) (equal pc 48) (equal pc 76)))
     (and (s14-physical-issue-source-domain pc src)
       (equal (s14-simple-physical-words pc src) (s14-simple-m1-transaction-reads (list ins locals) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :cases ((equal pc 1) (equal pc 48))
     :use (s14-delivery-extra-roles-on-three-sites (:instance s14-delivery-pack-embed-word (arg0 0)) s14-delivery-pack-lut-words)
     :in-theory (e/d (s14-delivery-live-site-p s14-delivery-ref-values s14-source-value s14-simple-four-words
           s14-simple-m1-transaction-reads s14-physical-issue-source-domain s14-entry-locals
           acl2::tp-address acl2::tp-index acl2::tp-indices acl2::tp-args acl2::tp-get)
        (s14-simple-physical-words s14-delivery-native-packed-slot s14-entry-indices s14-delivery-native-ext-domain
        s14-delivery-original-state-p s14-delivery-original-token s14-in-address-domain s14-fast-role-value s14-fast-source-word
        acl2::tp-read acl2::stories260k-fixed-rom (acl2::stories260k-fixed-rom))) :do-not-induct t))))
(defthm s14-all-fifty-native-issue-words-from-the-original-addressed-storage-and-rom
 (let* ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape)
   (and (s14-physical-issue-source-domain pc src)
     (equal (s14-simple-physical-words pc src)
            (s14-simple-m1-transaction-reads (list ins locals) ram (acl2::stories260k-fixed-rom) tape)))))
 :hints (("Goal" :cases ((eq (car (nth pc *s14-pc-insns*)) :embed) (eq (car (nth pc *s14-pc-insns*)) :lut))
       :use (s14-delivery-all-fast-sites-have-the-actual-ordered-operand-roles
             s14-delivery-generic-plain-result s14-delivery-embedding-and-lut-actual-four-words)
    :in-theory (union-theories (theory 'minimal-theory) '(s14-delivery-live-site-p s14-delivery-site-description
         unsigned-byte-p integer-range-p natp member-equal (:e car) (:e cdr) (:e consp) (:e equal)))
    :do-not-induct t)) :rule-classes nil)
(defthm s14-all-fifty-fitted-arithmetic-destination-values-from-the-original-stored-operands
 (let* ((ins (nth pc *s14-pc-insns*)) (locals (s14-entry-locals i j k ell pos))
        (src (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated)))
  (implies (and (s14-delivery-live-site-p pc i j k ell pos storage ext ram tape)
          (integerp other-mac) (integerp other-quotient) (integerp other-root))
   (equal (s14-routed-result-bus pc (nth 4 (s14-simple-physical-slot pc src initial side-state))
                                other-mac other-quotient other-root)
          (loghead 64 (nth 3 (acl2::tp-transaction (list ins locals) ram (acl2::stories260k-fixed-rom) tape))))))
 :hints (("Goal" :use (s14-all-fifty-native-issue-words-from-the-original-addressed-storage-and-rom
             s14-delivery-native-packed-slot-width
           (:instance s14-real-m1-fast-transaction-value-on-the-fitted-destination-data-bus
            (payload (s14-delivery-native-packed-slot pc i j k ell pos storage ext unrelated))
            (unrelated side-state) (rom (acl2::stories260k-fixed-rom))
            (decoded (list (nth pc *s14-pc-insns*) (s14-entry-locals i j k ell pos)))))
    :in-theory (union-theories (theory 'minimal-theory) '(s14-delivery-live-site-p unsigned-byte-p integer-range-p natp car-cons cdr-cons))
    :do-not-induct t)) :rule-classes nil)
