(in-package "SV")
(include-book "source-sampler-reference-lookup-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-the-indexed-mass-code-in-a-q30-table-is-bounded-by-one
  (implies (and (acl2::ts-q30-masses-p table) (natp index) (< index (len table)))
    (and (natp (nth index table)) (<= (nth index table) #x40000000)))
  :hints (("Goal"
           :induct (nth index table)
           :in-theory (enable acl2::ts-q30-masses-p len nth)))))

(local (defthmd s03-a-shifted-natural-address-below-the-cutoff-is-a-twelve-bit-word
  (implies (< (ash (nfix difference) -8) 4096)
    (and (natp (ash (nfix difference) -8))
         (unsigned-byte-p 12 (ash (nfix difference) -8))))
  :hints (("Goal"
           :in-theory (union-theories '(nfix unsigned-byte-p integer-range-p
                                        (:type-prescription bitops::ash-natp-type)
                                        (:e expt) (:e natp) (:e ash) natp)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-reference-exponential-table-has-all-4096-q30-entries
  (and (equal (len acl2::*s03-source-sampling-image*) 4096)
       (acl2::ts-q30-masses-p acl2::*s03-source-sampling-image*))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30)
           :in-theory (union-theories '((:e len) (:e equal)) (theory 'minimal-theory))))))

(defthmd stories260k-fit03-the-reference-exponential-lookup-including-the-cutoff-is-bounded-by-one-in-q30
  (let* ((address (ash (nfix difference) -8))
         (mass (s03-reference-sampler-lookup-word difference)))
    (and (natp mass) (<= mass #x40000000) (unsigned-byte-p 31 mass)
         (implies (<= 4096 address) (equal mass 0))))
  :hints (("Goal"
           :use (s03-the-reference-exponential-table-has-all-4096-q30-entries
                 s03-a-shifted-natural-address-below-the-cutoff-is-a-twelve-bit-word
                 (:instance s03-the-indexed-mass-code-in-a-q30-table-is-bounded-by-one
                            (table acl2::*s03-source-sampling-image*) (index (ash (nfix difference) -8)))
                 (:instance s03-the-sample-table-word-at-each-in-range-address-is-the-trained-reference-rom-read
                            (index (ash (nfix difference) -8))))
           :in-theory (union-theories '(s03-reference-sampler-lookup-word unsigned-byte-p integer-range-p
                                        natp (:e expt) (:e len) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-lookup-reference-state-update-projects-the-mass-it-sets
  (equal (acl2::tp-get field (acl2::tp-set key value state))
         (if (equal field key) value (acl2::tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(defthmd s03-the-reference-lookup-pin-saves-the-exact-bounded-mass-for-the-next-sum
  (b* ((rom acl2::*s14-trained-rom*)
       (next (mv-nth 0 (acl2::ts-cycle pins edge rom sampled)))
       (mass (s03-reference-sampler-lookup-word (acl2::tp-get :difference sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (equal (acl2::tp-get :phase sampled) :lookup)
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled)))
      (and (equal (acl2::tp-get :mass next) mass) (natp mass) (<= mass #x40000000))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-reference-exponential-lookup-including-the-cutoff-is-bounded-by-one-in-q30
                            (difference (acl2::tp-get :difference sampled)))
                 (:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom acl2::*s14-trained-rom*)
                            (acl2::s sampled) (acl2::field :mass)))
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update s03-reference-sampler-lookup-word
                                        s03-a-lookup-reference-state-update-projects-the-mass-it-sets
                                        member-equal mv-nth car-cons cdr-cons
                                        (:e equal) (:e zp) (:e endp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
