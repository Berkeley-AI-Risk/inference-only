(in-package "SV")
(include-book "source-pre-head-cache-sampled-issue"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-pre-head-memory-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-a-cache-dot-product-template-uses-its-single-cache-source-in-the-third-slot
  (let* ((operands (cddar decoded))
         (template (nth 2 operands))
         (key (acl2::tp-address template (cadr decoded))))
    (implies (and (member-equal bank '(:kc :vc))
                  (equal (car decoded) (nth (if (eq bank :kc) 43 51) *s14-pc-insns*)))
      (and (< 2 (len operands)) (consp template)
           (equal (s03-ordinary-reference-read-keys bank operands (cadr decoded)) (list key))
           (equal (acl2::tp-read key ram rom tape) (acl2::tp-read key ram nil nil)))))
  :hints (("Goal"
           :cases ((eq bank :kc))
           :in-theory (e/d (acl2::tp-address acl2::tp-read s03-ordinary-reference-read-keys nth member-equal)
                           (acl2::tp-indices acl2::tp-index acl2::tp-get))
           :do-not-induct t))))

(local (defthmd s03-the-decoded-third-cache-argument-is-the-word-read-from-the-selected-bank
  (b* ((pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (word (acl2::tp-read (car keys) (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (member-equal bank '(:kc :vc))
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)))
      (equal (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))) (list (car keys) word))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-a-cache-dot-product-template-uses-its-single-cache-source-in-the-third-slot
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg 2) (acl2::sampled sampled) (acl2::rom rom)))
           :in-theory (union-theories '(car-cons cdr-cons (:e <) (:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm stories260k-fit03-the-numbered-key-or-value-cache-operand-fits-the-lane-and-matches-the-physical-issue-slot
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & issue &) (s03-work-edge (s03-source-edge-environment waited issue-pin common)))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (word (cadr (nth 2 (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))))
    (implies (and (member-equal bank '(:kc :vc))
                  (s03-sampled-pre-head-memory-matches-p prior rom sampled greedy tail shadow dirty marks)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0))
      (and (signed-byte-p 16 word)
           (equal (nth 2 (s03-measured-paths (s260-operand-outputs) issue)) (loghead 64 word)))))
  :hints (("Goal"
           :use ((:instance s03-the-decoded-third-cache-argument-is-the-word-read-from-the-selected-bank (age 0))
                 (:instance stories260k-fit03-the-active-sampled-cache-read-word-fits-its-signed-sixteen-bit-issue-lane (age 0))
                 stories260k-fit03-the-physical-third-issue-argument-is-the-sampled-reference-cache-operand)
           :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                        car-cons cdr-cons)
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
