(in-package "SV")

(include-book "native-reached-issue-common"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "native-intake-writeback-transaction" :dir :fit14-writeback
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "routed-reached-product-widths" :dir :fit14-issue-domain-base
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s14-issue-reference-at-reached-site-p (history pc i j k ell pos limit rom ref)
  (and (equal rom (acl2::stories260k-fixed-rom))
       (equal ref (car (acl2::m5d-reference-cache-shadows-through history 1 rom (acl2::tp-reset) nil nil)))
       (acl2::m5d-live-coordinate-p pc 2 i j k ell pos limit)
       (equal (acl2::m5d-reference-cursor ref)
              (acl2::m5d-logical-cursor (list 1 0 pc 2 i j k ell pos limit)))
       (equal (len (acl2::tp-get :tape ref)) (1+ limit))
       (equal (acl2::tp-get :txn ref) (acl2::m5d-inflight rom ref))))

(defthmd s14-reached-issue-transaction-is-the-canonical-fitted-prefix-transaction
  (let* ((tape (acl2::tp-get :tape ref))
         (index (acl2::m5d-pc-index pc ell pos i j k))
         (prefix (acl2::m5d-computational-prefix-at-site pc index ell pos rom tape))
         (decoded (s14-selected-entry-decoded-op pc i j k ell pos)))
    (implies (s14-issue-reference-at-reached-site-p history pc i j k ell pos limit rom ref)
      (equal (acl2::tp-get :txn ref) (acl2::tp-transaction decoded prefix rom tape))))
  :hints (("Goal"
    :use ((:instance acl2::m5d-every-original-reached-operation-uses-the-fitted-position-layer-and-block-prefix
            (acl2::history history) (acl2::edge 1) (acl2::rom rom)
            (acl2::pc pc) (acl2::age 2) (acl2::i i) (acl2::j j) (acl2::k k)
            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit))
          (:instance s14-intake-slot-transaction-is-the-literal-original-cursor-transaction
            (age 2)
            (ram (acl2::m5d-computational-prefix-at-site pc
                    (acl2::m5d-pc-index pc ell pos i j k) ell pos rom (acl2::tp-get :tape ref)))
            (tape (acl2::tp-get :tape ref))))
    :in-theory (union-theories '(s14-issue-reference-at-reached-site-p acl2::m5d-cursor-transaction)
       (theory 'minimal-theory))
    :do-not '(preprocess) :do-not-induct t)))
