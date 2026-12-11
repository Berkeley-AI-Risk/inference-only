(in-package "SV")
(include-book "source-pre-head-reference-fresh-prefix"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-fitted-kv-read-transaction/reference-fitted-kv-read-transaction" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-cache-operand-recipe-supplies-its-reference-key-as-the-third-mac-argument
  (let* ((operands (cddar decoded))
         (indexes (cadr decoded))
         (key (acl2::tp-address (nth 2 operands) indexes))
         (args (cadr (acl2::tp-transaction decoded ram rom tape))))
    (implies (and (member-equal bank '(:kc :vc))
                  (equal (car decoded) (nth (if (eq bank :kc) 43 51) *s14-pc-insns*)))
      (and (equal (s03-ordinary-reference-read-keys bank operands indexes) (list key))
           (equal (nth 2 args) (list key (acl2::tp-read key ram nil nil))))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (acl2::tp-transaction acl2::tp-args acl2::tp-address acl2::tp-read
                            s03-ordinary-reference-read-keys nth member-equal)
                           (acl2::tp-indices acl2::tp-index acl2::tp-value acl2::tp-get))
           :do-not-induct t))))

(defthm stories260k-fit03-the-active-sampled-cache-read-word-fits-its-signed-sixteen-bit-issue-lane
  (b* ((pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (word (acl2::tp-read (car keys) (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (member-equal bank '(:kc :vc))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (signed-byte-p 16 word)))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampled-reference-active-instruction-and-clock-match-the-pre-head-access-table
                            (pc (if (eq bank :kc) 43 51)))
                 (:instance stories260k-fit03-the-active-sampled-pre-head-transaction-is-the-fresh-reference-at-its-fitted-site
                            (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-the-cache-operand-recipe-supplies-its-reference-key-as-the-third-mac-argument
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::m5d-pc43-and-pc51-canonical-transaction-cache-arguments-are-signed16
                            (acl2::pc (if (eq bank :kc) 43 51)) (acl2::age age)
                            (acl2::i i) (acl2::j j) (acl2::k k) (acl2::ell ell) (acl2::pos pos) (acl2::limit limit)
                            (acl2::rom rom) (acl2::tape (acl2::tp-get :tape sampled))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction acl2::m5d-cursor-transaction
                                        member-equal car-cons cdr-cons (:e <) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
