(in-package "SV")
(include-book "sampler-physical-score-load"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-physical-read-row-clock (phase index packed)
  (svexlist-eval *s03-row-read-equations*
    (s03-live-sampler-env phase (list (cons "rows" packed) (cons "row" index)))))

(defun s03-sampler-packed-rows-fit-p (packed)
  (and (4vec-p packed)
       (unsigned-byte-p 20480 (4vec->upper packed))
       (unsigned-byte-p 20480 (4vec->lower packed))))

(local (defthmd s03-slot-to-physical-row-index-is-natural
  (implies (unsigned-byte-p 9 index) (natp (s03-sampler-row-lsb index)))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(defthm stories260k-fit03-source-read-score-and-read-mass-clock-exactly-the-selected-row
  (implies (and (or (equal phase 1) (equal phase 8)) (unsigned-byte-p 9 index)
                (s03-sampler-packed-rows-fit-p packed))
    (equal (s03-physical-read-row-clock phase index packed)
           (list (s03-read-physical-sampler-row index packed) (if (equal phase 1) 2 9))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-source-sampler-reads-the-selected-physical-row
                            (row index) (upper (4vec->upper packed)) (lower (4vec->lower packed)))
                 (:instance s03-four-state-row-select-is-two-integer-slices
                            (lsb (s03-sampler-row-lsb index)))
                 s03-slot-to-physical-row-index-is-natural
                 (:instance 4vec-elim (x packed)))
           :in-theory (union-theories '(s03-physical-read-row-clock s03-read-physical-sampler-row
                                        s03-sampler-packed-rows-fit-p (:e unsigned-byte-p))
                                      (theory 'minimal-theory))))
  :rule-classes nil)
