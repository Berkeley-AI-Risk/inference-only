(in-package "SV")
(include-book "source-packet-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-parser-prefix-p (partial)
  (and (true-listp partial)
       (or (endp partial) (equal (car partial) #xa5))
       (<= (len partial) (if (equal (cadr partial) 3) 19 4))))

(defund s03-parser-prefix-matches-registers-p (partial index opcode lo hi crc)
  (and (s03-parser-prefix-p partial)
       (equal index (len partial))
       (implies (<= 2 index) (equal opcode (nth 1 partial)))
       (implies (<= 3 index) (equal lo (nth 2 partial)))
       (implies (and (<= 4 index) (not (equal opcode 3))) (equal hi (nth 3 partial)))
       (implies (consp partial) (equal crc (acl2::tp-crc partial 0)))))

(local (defthmd s03-parser-crc-of-one-more-byte
  (equal (acl2::tp-crc (append partial (list byte)) crc)
         (acl2::tp-crc (list byte) (acl2::tp-crc partial crc)))
  :hints (("Goal" :induct (acl2::tp-crc partial crc)))))

(local (defthmd s03-parser-merge-settings-detection
  (implies (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
    (iff (and (<= 2 index) (equal opcode 3)) (equal (cadr partial) 3)))
  :hints (("Goal" :in-theory (enable s03-parser-prefix-matches-registers-p
                                     s03-parser-prefix-p nth)))))

(defthm stories260k-fit03-packet-cut-and-reference-parse-agree-on-timeout-and-frame-boundary
  (implies (and (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
                (or (null byte) (unsigned-byte-p 8 byte)) (natp age))
    (b* ((valid (if (null byte) 0 1))
         (outputs (s03-packet-controls 1 valid 0 index opcode lo hi crc byte age length
                                      core-busy sampler-busy 0 0))
         ((mv packet & &) (acl2::ts-parse byte partial age)))
      (and (equal (nth 0 outputs) (if (equal packet :timeout) 1 0))
           (equal (and (consp packet) t)
                  (and byte (equal index (if (and (<= 2 index) (equal opcode 3)) 19 4)))))))
  :hints (("Goal"
           :use (s03-parser-merge-settings-detection)
           :in-theory (enable s03-parser-prefix-matches-registers-p s03-parser-prefix-p
                              s03-packet-controls acl2::ts-parse)))
  :rule-classes nil)

(defthm stories260k-fit03-parser-cut-maintains-the-reference-partial-packet-and-crc
  (implies (and (s03-parser-prefix-matches-registers-p partial index opcode lo hi crc)
                (or (null byte) (unsigned-byte-p 8 byte)) (natp age) (<= age 9359))
    (b* ((valid (if (null byte) 0 1))
         (next (s03-parser-register-spec 1 valid 0 index opcode lo hi crc byte age length
                                         core-busy sampler-busy 0 0 pending-seed cached))
         ((mv & partial-next age-next) (acl2::ts-parse byte partial age)))
      (and (s03-parser-prefix-matches-registers-p partial-next
              (nth 0 next) (nth 1 next) (nth 2 next) (nth 3 next) (nth 4 next))
           (implies (equal (cadr partial-next) 3) (equal (nth 5 next) age-next)))))
  :hints (("Goal"
           :use (s03-parser-merge-settings-detection
                 (:instance s03-parser-crc-of-one-more-byte (crc 0)))
           :in-theory (e/d (s03-parser-prefix-matches-registers-p s03-parser-prefix-p
                            s03-parser-register-spec s03-packet-controls acl2::ts-parse)
                           (acl2::tp-crc))))
  :rule-classes nil)
