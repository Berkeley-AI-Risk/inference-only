(in-package "SV")
(include-book "sampler-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-replace-forty-bits (lsb bits word)
  (logapp lsb bits (logapp 40 word (logtail (+ 40 lsb) bits))))

(defthmd s03-select-forty-bits-after-replacement
  (implies (and (natp select) (natp store)
                (or (equal select store) (<= (+ 40 select) store) (<= (+ 40 store) select)))
    (equal (loghead 40 (logtail select (s03-replace-forty-bits store bits word)))
           (if (equal select store) (loghead 40 word) (loghead 40 (logtail select bits)))))
  :hints (("Goal" :cases ((equal select store) (< select store))
           :in-theory (e/d (s03-replace-forty-bits)
                           (loghead logtail logapp)))))

(defun s03-sampler-row-value (index packed)
  (loghead 40 (logtail (s03-sampler-row-lsb index) packed)))

(defun s03-sampler-row-update (index packed word)
  (s03-replace-forty-bits (s03-sampler-row-lsb index) packed word))

(defthm stories260k-fit03-sampler-row-update-preserves-every-other-row
  (implies (and (unsigned-byte-p 9 read-addr) (unsigned-byte-p 9 write-addr))
    (equal (s03-sampler-row-value read-addr (s03-sampler-row-update write-addr packed word))
           (if (equal read-addr write-addr) (loghead 40 word)
             (s03-sampler-row-value read-addr packed))))
  :hints (("Goal"
           :use ((:instance s03-select-forty-bits-after-replacement
                            (select (s03-sampler-row-lsb read-addr))
                            (store (s03-sampler-row-lsb write-addr))
                            (bits packed)))
           :in-theory (enable unsigned-byte-p integer-range-p)))
  :rule-classes nil)
