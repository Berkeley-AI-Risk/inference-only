(in-package "SV")
(include-book "source-sampler-sum-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-rows"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-sampler-sum-fields-have-fixed-vector-positions
  (and (equal (nth 1 saved) (cadr saved))
       (equal (nth 4 saved) (car (cddddr saved)))
       (equal (nth 7 saved) (cadddr (cddddr saved))))
  :hints (("Goal" :in-theory (enable nth)))))

(defthmd s03-sampler-mass-and-total-advance-together-on-the-local-sum-clock
  (b* ((row (nth 1 saved)) (mass (nth 10 saved)) (total (nth 7 saved))
       (after (s03-sampler-local-clock saved (list 1 0 0 seed 0 index payload) rom)))
    (implies (and (equal (len saved) 18) (equal (car saved) 4)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
      (and (equal (car after) (if (equal row 511) 5 1))
           (equal (nth 1 after) (loghead 9 (1+ row)))
           (equal (nth 4 after) (s03-physical-mass-store row mass (nth 4 saved)))
           (equal (nth 7 after) (+ total mass)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-stores-the-mass-and-advances-the-total
                            (score payload)))
           :in-theory (union-theories '(s03-select-sampler-field-expressions
                                        s03-sampler-sum-fields-have-fixed-vector-positions
                                        member-equal car-cons cdr-cons cons-equal (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-sampler-sum-words-are-naturals
  (implies (unsigned-byte-p width value)
    (equal (nfix value) value))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-a-sampled-reference-field-update-preserves-another-field
  (equal (acl2::tp-get field (acl2::tp-set key value state))
         (if (equal field key) value (acl2::tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable acl2::tp-set acl2::tp-get put-assoc-equal)))))

(defthmd s03-reference-sum-clock-stores-the-addressed-mass-and-adds-it-to-the-total
  (b* ((row (acl2::tp-get :row sampled))
       (mass (acl2::tp-get :mass sampled))
       (total (acl2::tp-get :total sampled))
       ((mv next events &) (acl2::ts-sample-clock rom sampled))
       (owner (acl2::tp-get :owner sampled)))
    (implies (and (equal (acl2::tp-get :phase sampled) :sum)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
      (and (equal (acl2::tp-get :phase next) (if (equal row 511) :draw-sum :read-score))
           (equal (acl2::tp-get :row next) (mod (1+ row) 512))
           (equal (acl2::tp-get :rows next) (acl2::tp-get :rows (acl2::ts-write-row row mass sampled)))
           (equal (acl2::tp-get :total next) (+ total mass))
           (equal events (list (list :mass-store owner row mass) (list :mass-add owner total mass (+ total mass)))))))
  :hints (("Goal"
           :use ((:instance s03-sampler-sum-words-are-naturals (width 9) (value (acl2::tp-get :row sampled)))
                 (:instance s03-sampler-sum-words-are-naturals (width 31) (value (acl2::tp-get :mass sampled)))
                 (:instance s03-sampler-sum-words-are-naturals (width 39) (value (acl2::tp-get :total sampled))))
           :in-theory (union-theories '(acl2::ts-sample-clock acl2::ts-update
                                        s03-a-sampled-reference-field-update-preserves-another-field
                                        car-cons cdr-cons nth mv-nth member-equal
                                        (:e endp) (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
