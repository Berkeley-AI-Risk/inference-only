(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-selected-memory-key-in-the-argument-list-returns-the-reference-read
  (let ((entry (assoc-equal key (acl2::tp-args templates indexes ram rom tape))))
    (implies (and entry (consp key))
      (equal (cadr entry) (acl2::tp-read key ram rom tape))))
  :hints (("Goal"
           :induct (acl2::tp-args templates indexes ram rom tape)
           :in-theory (e/d (acl2::tp-args assoc-equal)
                           (acl2::tp-address acl2::tp-read acl2::tp-index))))))

(local (defthm s03-extra-indexed-rom-reads-do-not-change-searches-for-a-memory-key
  (implies (and (consp key) (not (equal (car key) :rom)))
    (equal (assoc-equal key (append args (list (list (cons :rom address) value))))
           (assoc-equal key args)))
  :hints (("Goal" :induct (append args (list (list (cons :rom address) value)))
           :in-theory (enable assoc-equal)))))

(defthmd s03-a-selected-non-rom-transaction-argument-is-the-intended-reference-read
  (let ((selected (assoc-equal key (cadr (acl2::tp-transaction decoded ram rom tape)))))
    (implies (and selected (consp key) (not (equal (car key) :rom)))
      (equal (cadr selected) (acl2::tp-read key ram rom tape))))
  :hints (("Goal"
           :use ((:instance s03-a-selected-memory-key-in-the-argument-list-returns-the-reference-read
                            (templates (cddar decoded)) (indexes (cadr decoded))))
           :in-theory (e/d (acl2::tp-transaction)
                           (acl2::tp-args acl2::tp-address acl2::tp-read acl2::tp-value
                            binary-append assoc-equal (acl2::tau-system)))
           :do-not-induct t)))

(defthmd s03-a-selected-sampled-memory-key-reads-the-word-from-the-fresh-fitted-prefix
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (index (acl2::m5d-pc-index pc ell pos i j k))
       (tape (acl2::tp-get :tape sampled))
       (ram (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape))
       (tx (acl2::s03-sampled-decoded-transaction rom sampled))
       (selected (assoc-equal key (cadr tx))))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  selected (consp key) (not (equal (car key) :rom)))
      (equal (cadr selected) (acl2::tp-read key ram rom tape))))
  :hints (("Goal"
           :use (stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                 (:instance s03-a-selected-non-rom-transaction-argument-is-the-intended-reference-read
                            (tape (acl2::tp-get :tape sampled))
                            (decoded (acl2::tp-decode (acl2::m5d-source-block pc ell pos)
                                                       (acl2::m5d-pc-index pc ell pos i j k)))
                            (ram (acl2::m5d-computational-prefix-at-site
                                    pc (acl2::m5d-pc-index pc ell pos i j k)
                                    ell pos rom (acl2::tp-get :tape sampled)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
