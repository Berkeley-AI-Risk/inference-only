(in-package "SV")
(include-book "sampler-row-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defthmd s03-four-state-row-select-is-two-integer-slices
  (implies (and (natp lsb) (4vec-p packed))
           (equal (4vec-part-select lsb 40 packed)
                  (4vec (loghead 40 (logtail lsb (4vec->upper packed)))
                        (loghead 40 (logtail lsb (4vec->lower packed))))))
  :hints (("Goal"
           :in-theory (enable 4vec-part-select 4vec-zero-ext 4vec-rsh 4vec-shift-core
                              2vec-p 2vec->val 2vec 4vec->upper 4vec->lower))))

(defthmd s03-four-state-row-install-is-two-integer-replacements
  (implies (and (natp lsb) (4vec-p packed) (4vec-p data))
    (equal (4vec-part-install lsb 40 packed data)
           (4vec (s03-replace-forty-bits lsb (4vec->upper packed) (4vec->upper data))
                 (s03-replace-forty-bits lsb (4vec->lower packed) (4vec->lower data)))))
  :hints (("Goal"
           :in-theory (enable 4vec-part-install 4vec-concat 4vec-rsh 4vec-shift-core
                              2vec-p 2vec->val 2vec 4vec->upper 4vec->lower
                              s03-replace-forty-bits))))

(local (defthmd s03-sampler-row-word-is-a-truncation
  (implies (4vec-p data)
    (equal (4vec-concat 40 data 0)
           (4vec (loghead 40 (4vec->upper data))
                 (loghead 40 (4vec->lower data)))))
  :hints (("Goal" :in-theory (enable 4vec-concat 4vec->upper 4vec->lower)))))

(local (defthmd s03-in-bounds-sampler-row-bit-index-is-natural
  (implies (unsigned-byte-p 9 index)
           (natp (s03-sampler-row-lsb index)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-four-state-sampler-row-update-preserves-every-other-row
  (implies (and (unsigned-byte-p 9 read-addr) (unsigned-byte-p 9 write-addr)
                (4vec-p packed) (4vec-p data))
           (equal (4vec-part-select (s03-sampler-row-lsb read-addr) 40
                                    (4vec-part-install (s03-sampler-row-lsb write-addr) 40 packed data))
                  (if (equal read-addr write-addr) (4vec-concat 40 data 0)
                    (4vec-part-select (s03-sampler-row-lsb read-addr) 40 packed))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-sampler-row-update-preserves-every-other-row
                            (packed (4vec->upper packed)) (word (4vec->upper data)))
                 (:instance stories260k-fit03-sampler-row-update-preserves-every-other-row
                            (packed (4vec->lower packed)) (word (4vec->lower data))))
           :in-theory (e/d (s03-four-state-row-select-is-two-integer-slices
                            s03-four-state-row-install-is-two-integer-replacements
                            s03-sampler-row-word-is-a-truncation
                            s03-in-bounds-sampler-row-bit-index-is-natural
                            s03-sampler-row-value s03-sampler-row-update)
                           (4vec-part-select 4vec-part-install 4vec-concat
                            4vec-zero-ext 4vec->upper 4vec->lower 4vec 4vec-equal
                            s03-sampler-row-lsb unsigned-byte-p integer-range-p))
           :do-not '(eliminate-destructors)))
  :rule-classes nil)
