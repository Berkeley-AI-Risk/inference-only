(in-package "SV")

(include-book "embedding-auth-metadata-image"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(defund fq468-tied-real-metadata-record-p (record)
  (let ((multiplier (loghead 16 (logtail 8 record)))
        (exponent (logext 8 (loghead 8 record))))
    (and (unsigned-byte-p 24 record) (< 0 multiplier) (< multiplier 32768)
         (<= -12 exponent) (<= exponent -10))))

(defun fq468-tied-metadata-records-legal-p (count word first-lane real-lanes)
  (if (zp count)
      t
    (and (if (< first-lane real-lanes)
             (fq468-tied-real-metadata-record-p (loghead 32 word))
           (equal (loghead 32 word) 0))
         (fq468-tied-metadata-records-legal-p (1- count) (logtail 32 word)
                                            (+ 1 first-lane) real-lanes))))

(defun fq468-tied-metadata-words-legal-p (words first-lane real-lanes)
  (if (endp words)
      t
    (and (unsigned-byte-p 256 (car words))
         (fq468-tied-metadata-records-legal-p 8 (car words) first-lane real-lanes)
         (fq468-tied-metadata-words-legal-p (cdr words) (+ 8 first-lane) real-lanes))))

(defthm fq468-pinned-tied-metadata-checks-all-real-and-ragged-records
  (and (equal (len *fq468-pinned-embedding-metadata-words*) 504)
       (fq468-tied-metadata-words-legal-p *fq468-pinned-embedding-metadata-words* 0 4019))
  :hints (("Goal" :in-theory (enable fq468-tied-real-metadata-record-p)))
  :rule-classes nil)

(local (defun fq468-tied-metadata-word-index-induction (index words first-lane)
  (if (or (zp index) (endp words))
      first-lane
    (fq468-tied-metadata-word-index-induction (1- index) (cdr words) (+ 8 first-lane)))))

(local (defthm fq468-tied-metadata-words-give-the-indexed-word-conditions
  (implies (and (natp index) (< index (len words)) (integerp first-lane)
                (fq468-tied-metadata-words-legal-p words first-lane real-lanes))
           (and (unsigned-byte-p 256 (nth index words))
                (fq468-tied-metadata-records-legal-p 8 (nth index words) (+ first-lane (* 8 index)) real-lanes)))
  :hints (("Goal" :induct (fq468-tied-metadata-word-index-induction index words first-lane)
           :in-theory (e/d (fq468-tied-metadata-words-legal-p nth len)
                           (fq468-tied-metadata-records-legal-p unsigned-byte-p))))
  :rule-classes nil))

(local (defun fq468-tied-metadata-record-index-induction (index count word first-lane)
  (if (or (zp index) (zp count))
      (cons word first-lane)
    (fq468-tied-metadata-record-index-induction (1- index) (1- count) (logtail 32 word) (+ 1 first-lane)))))

(local (defthm fq468-tied-metadata-indexed-record-has-its-required-format
  (let ((record (loghead 32 (logtail (* 32 index) word))))
    (implies (and (natp index) (natp count) (< index count) (integerp word) (integerp first-lane)
                  (fq468-tied-metadata-records-legal-p count word first-lane real-lanes))
             (if (< (+ first-lane index) real-lanes)
                 (fq468-tied-real-metadata-record-p record)
               (equal record 0))))
  :hints (("Goal" :induct (fq468-tied-metadata-record-index-induction index count word first-lane)
           :in-theory (e/d (fq468-tied-metadata-records-legal-p bitops::logtail-of-logtail)
                           (fq468-tied-real-metadata-record-p loghead logtail))))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-fix-of-number
  (implies (acl2-numberp value) (equal (fix value) value))
  :hints (("Goal" :in-theory (enable fix)))))

(local (defthm fq468-pinned-tied-metadata-word-has-its-group-conditions
  (let ((word (nth word-index *fq468-pinned-embedding-metadata-words*)))
    (implies (and (natp word-index) (< word-index 504))
             (and (unsigned-byte-p 256 word)
                  (fq468-tied-metadata-records-legal-p 8 word (* 8 word-index) 4019))))
  :hints (("Goal"
           :use (fq468-pinned-tied-metadata-checks-all-real-and-ragged-records
                 (:instance fq468-tied-metadata-words-give-the-indexed-word-conditions
                   (index word-index) (words *fq468-pinned-embedding-metadata-words*)
                   (first-lane 0) (real-lanes 4019)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(acl2::unicity-of-0 fq468-tied-metadata-fix-of-number
                                        (:executable-counterpart len)))
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-metadata-first-lane-is-integer
  (implies (natp word-index) (integerp (* 8 word-index)))
  :rule-classes nil))

(defthm fq468-pinned-tied-metadata-indexed-record-is-legal-or-zero-padding
  (let* ((word (nth word-index *fq468-pinned-embedding-metadata-words*))
         (record (loghead 32 (logtail (* 32 record-index) word))))
    (implies (and (natp word-index) (< word-index 504) (unsigned-byte-p 3 record-index))
             (and (unsigned-byte-p 256 word)
                  (if (< (+ (* 8 word-index) record-index) 4019)
                      (fq468-tied-real-metadata-record-p record)
                    (equal record 0)))))
  :hints (("Goal"
           :use (fq468-pinned-tied-metadata-word-has-its-group-conditions
                 fq468-tied-metadata-first-lane-is-integer
                 (:instance fq468-tied-metadata-indexed-record-has-its-required-format
                   (word (nth word-index *fq468-pinned-embedding-metadata-words*))
                   (index record-index) (count 8) (first-lane (* 8 word-index)) (real-lanes 4019)))
           :in-theory (union-theories (theory 'minimal-theory)
                                      '(unsigned-byte-p integer-range-p
                                        acl2::natp-when-gte-0 acl2::natp-when-integerp
                                        (:executable-counterpart expt)))
           :do-not-induct t))
  :rule-classes nil)

(defthm fq468-tied-metadata-group-lane-agrees-with-global-vocabulary-index
  (let ((lane (+ (* 8 word-index) record-index)))
    (implies (and (natp group) (< group 63)
                  (unsigned-byte-p 3 word-index) (unsigned-byte-p 3 record-index))
             (iff (< lane (if (equal group 62) 51 64))
                  (< (+ (* 64 group) lane) 4019))))
  :hints (("Goal" :cases ((<= group 61)) :in-theory (enable natp unsigned-byte-p) :do-not-induct t))
  :rule-classes nil)

(local (include-book "arithmetic-3/top" :dir :system))
(local (include-book "ihs/logops-lemmas" :dir :system))

(local (defthm fq468-tied-token-metadata-indices
  (implies (and (unsigned-byte-p 12 token) (< token 4019))
           (and (natp (logtail 6 token)) (< (logtail 6 token) 63)
                (natp (logtail 3 token)) (< (logtail 3 token) 504)))
  :hints (("Goal"
           :use ((:instance acl2::floor-bounds-1 (x token) (y 8))
                 (:instance acl2::floor-bounds-1 (x token) (y 64)))
           :in-theory (enable logtail)))
  :rule-classes nil))

(local (defthm fq468-tied-header-low-and-high-parts
  (implies (and (natp size) (integerp x))
           (equal (+ (* (expt 2 size) (logtail size x)) (loghead size x)) x))
  :hints (("Goal" :use ((:instance acl2::logapp-loghead-logtail (acl2::size size) (i x)))
           :in-theory (enable logapp)))
  :rule-classes nil))

(local (defthm fq468-tied-header-word-index-is-the-token-word-index
  (implies (natp token)
           (equal (+ (* 8 (logtail 6 token)) (logtail 3 (loghead 6 token)))
                  (logtail 3 token)))
  :hints (("Goal"
           :use ((:instance bitops::logtail-of-logtail (n 3) (m 3) (x token))
                 (:instance bitops::logtail-of-loghead (n 3) (m 6) (x token))
                 (:instance fq468-tied-header-low-and-high-parts (size 3) (x (logtail 3 token))))
           :in-theory (disable bitops::logtail-of-logtail bitops::logtail-of-loghead loghead logtail)))
  :rule-classes nil))

(local (defthm fq468-tied-header-token-is-in-a-real-group-lane
  (implies (and (unsigned-byte-p 12 token) (< token 4019))
           (< (loghead 6 token) (if (equal (logtail 6 token) 62) 51 64)))
  :hints (("Goal"
           :use (fq468-tied-token-metadata-indices
                 (:instance fq468-tied-metadata-group-lane-agrees-with-global-vocabulary-index
                   (group (logtail 6 token))
                   (word-index (logtail 3 (loghead 6 token)))
                   (record-index (loghead 3 (loghead 6 token))))
                 (:instance fq468-tied-header-low-and-high-parts (size 3) (x (loghead 6 token)))
                 (:instance fq468-tied-header-low-and-high-parts (size 6) (x token)))
           :in-theory (disable loghead logtail)
           :do-not-induct t))
  :rule-classes nil))

(local (defthm fq468-tied-header-token-record-address
  (let* ((lane (loghead 6 token))
         (word-index (+ (* 8 (logtail 6 token)) (logtail 3 lane)))
         (record-index (loghead 3 lane)))
    (implies (and (unsigned-byte-p 12 token) (< token 4019))
             (and (equal word-index (logtail 3 token))
                  (equal record-index (loghead 3 token))
                  (natp word-index) (< word-index 504)
                  (unsigned-byte-p 3 record-index)
                  (< (+ (* 8 word-index) record-index) 4019))))
  :hints (("Goal"
           :use (fq468-tied-token-metadata-indices fq468-tied-header-word-index-is-the-token-word-index
                 (:instance fq468-tied-header-low-and-high-parts (size 3) (x token)))
           :in-theory (e/d (bitops::loghead-of-loghead-1) (loghead logtail))
           :do-not-induct t))
  :rule-classes nil))

(defthm fq468-pinned-tied-metadata-record-for-the-selected-token-lane
  (let* ((group (logtail 6 token))
         (lane (loghead 6 token))
         (word-index (+ (* 8 group) (logtail 3 lane)))
         (record-index (loghead 3 lane))
         (word (nth word-index *fq468-pinned-embedding-metadata-words*))
         (record (loghead 32 (logtail (* 32 record-index) word))))
    (implies (and (unsigned-byte-p 12 token) (< token 4019))
             (and (equal word-index (logtail 3 token))
                  (equal record-index (loghead 3 token))
                  (< lane (if (equal group 62) 51 64))
                  (unsigned-byte-p 256 word)
                  (fq468-tied-real-metadata-record-p record))))
  :hints (("Goal"
           :use (fq468-tied-header-token-record-address fq468-tied-header-token-is-in-a-real-group-lane
                 (:instance fq468-pinned-tied-metadata-indexed-record-is-legal-or-zero-padding
                   (word-index (+ (* 8 (logtail 6 token)) (logtail 3 (loghead 6 token))))
                   (record-index (loghead 3 (loghead 6 token)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
