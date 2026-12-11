(in-package "SV")
(include-book "source-pre-head-cache-ports"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-scratch-reference-addresses"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defun s03-cache-operand-templates (bank templates)
  (if (endp templates) nil
    (if (equal (caar templates) bank)
        (cons (car templates) (s03-cache-operand-templates bank (cdr templates)))
      (s03-cache-operand-templates bank (cdr templates))))))

(local (defund s03-the-cache-shape-of-the-reference-template-is-checked-p (pc bank)
  (let* ((insn (nth pc *s14-pc-insns*))
         (dst (cadr insn))
         (read (if (eq bank :kc) 43 51))
         (write (if (eq bank :kc) 38 39)))
    (and (equal (s03-cache-operand-templates bank (cddr insn))
                (if (equal pc read) (list (list bank 'acl2::ell 'acl2::j '(acl2::kvcoord acl2::i acl2::k))) nil))
         (equal (equal (car dst) bank) (equal pc write))
         (implies (equal pc write) (equal dst (list bank 'acl2::ell 'acl2::pos 'acl2::i)))))))

(local (defun s03-the-cache-shapes-of-the-reference-templates-are-checked-p (count bank)
  (if (zp count) t
    (and (s03-the-cache-shape-of-the-reference-template-is-checked-p (1- count) bank)
         (s03-the-cache-shapes-of-the-reference-templates-are-checked-p (1- count) bank)))))

(local (defthmd s03-the-reference-cache-table-has-exactly-two-reads-and-two-stores
  (and (s03-the-cache-shapes-of-the-reference-templates-are-checked-p 98 :kc)
       (s03-the-cache-shapes-of-the-reference-templates-are-checked-p 98 :vc))
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-the-cache-shapes-of-the-reference-templates-are-checked-p))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-checked-reference-cache-table-covers-its-numbered-site
  (implies (and (natp pc) (< pc (nfix count))
                (s03-the-cache-shapes-of-the-reference-templates-are-checked-p count bank))
    (s03-the-cache-shape-of-the-reference-template-is-checked-p pc bank))
  :hints (("Goal"
           :induct (s03-the-cache-shapes-of-the-reference-templates-are-checked-p count bank)
           :in-theory (e/d (s03-the-cache-shapes-of-the-reference-templates-are-checked-p)
                           (s03-the-cache-shape-of-the-reference-template-is-checked-p))))))

(local (defthmd s03-evaluating-the-filtered-cache-templates-produces-the-addressed-reference-keys
  (equal (s03-ordinary-reference-read-keys bank templates indexes)
         (s03-ordinary-reference-read-keys bank (s03-cache-operand-templates bank templates) indexes))
  :hints (("Goal" :induct (s03-cache-operand-templates bank templates)
           :in-theory (e/d (s03-cache-operand-templates s03-ordinary-reference-read-keys)
                           (acl2::tp-address))))))

(local (defthmd s03-a-numbered-cache-template-addresses-the-matching-logical-fields
  (let ((indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (not (eq bank :rom)) (natp i) (natp j) (natp k) (natp ell) (natp pos))
      (and (equal (acl2::tp-address (list bank 'acl2::ell 'acl2::j '(acl2::kvcoord acl2::i acl2::k))
                                    indexes)
                  (list bank ell j (+ (* 8 (logtail 1 i)) k)))
           (equal (acl2::tp-address (list bank 'acl2::ell 'acl2::pos 'acl2::i) indexes)
                  (list bank ell pos i)))))
  :hints (("Goal"
           :use ((:instance bitops::floor-to-logtail (bitops::n 1) (bitops::i i)))
           :in-theory (e/d (acl2::s03-numbered-site-index-environment acl2::tp-address acl2::tp-indices
                            acl2::tp-index acl2::tp-get assoc-equal)
                           (floor logtail))
           :do-not-induct t))))

(local (defthmd s03-the-decoded-address-keeps-its-bank-tag
  (equal (car (acl2::tp-address template indexes)) (car template))
  :hints (("Goal"
           :in-theory (enable acl2::tp-address)))))

(defthmd s03-a-released-cache-template-denotes-the-decoded-logical-keys
  (let* ((insn (nth pc *s14-pc-insns*))
         (indexes (acl2::s03-numbered-site-index-environment i j k ell pos))
         (dst (acl2::tp-address (cadr insn) indexes)))
    (implies (and (member-equal bank '(:kc :vc)) (natp pc) (< pc 98)
                  (natp i) (natp j) (natp k) (natp ell) (natp pos))
      (and (equal (s03-ordinary-reference-read-keys bank (cddr insn) indexes)
                  (if (equal pc (if (eq bank :kc) 43 51))
                      (list (list bank ell j (+ (* 8 (logtail 1 i)) k))) nil))
           (equal (equal (car dst) bank) (equal pc (if (eq bank :kc) 38 39)))
           (implies (equal pc (if (eq bank :kc) 38 39))
             (equal dst (list bank ell pos i))))))
  :hints (("Goal"
           :use (s03-the-reference-cache-table-has-exactly-two-reads-and-two-stores
                 (:instance s03-the-checked-reference-cache-table-covers-its-numbered-site (count 98))
                 s03-a-numbered-cache-template-addresses-the-matching-logical-fields
                 (:instance s03-evaluating-the-filtered-cache-templates-produces-the-addressed-reference-keys
                            (templates (cddr (nth pc *s14-pc-insns*)))
                            (indexes (acl2::s03-numbered-site-index-environment i j k ell pos))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-the-cache-shape-of-the-reference-template-is-checked-p
                                        s03-ordinary-reference-read-keys s03-the-decoded-address-keeps-its-bank-tag
                                        member-equal endp car-cons cdr-cons (:e nth) (:e eq) (:e equal)
                                        (:e nfix) (:e <) (:e natp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-the-same-decoded-cache-operand-indexes-produce-the-same-read-keys
  (implies (acl2::s03-normalized-reference-index-environments-agree-p left right)
    (equal (s03-ordinary-reference-read-keys bank templates left)
           (s03-ordinary-reference-read-keys bank templates right)))
  :hints (("Goal" :induct (s03-ordinary-reference-read-keys bank templates left)
           :in-theory (e/d (s03-ordinary-reference-read-keys)
                           (acl2::tp-address acl2::s03-normalized-reference-index-environments-agree-p)))
          ("Subgoal *1/2"
           :use ((:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (address (car templates)) (acl2::left left) (acl2::right right))))))

(defthmd s03-a-progress-cursor-has-natural-cache-coordinates
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (natp pc) (natp i) (natp j) (natp k) (natp ell) (natp pos)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp
                                        len true-listp nth car-cons cdr-cons
                                        (:e expt) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-the-released-pre-head-cache-controls-address-the-active-sampled-instruction-keys
  (b* (((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((list re ra we wa) (s03-pre-head-cache-controls bank pre))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (destination (acl2::tp-address (cadar decoded) (cadr decoded)))
       (read-keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (retire (equal age (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7))))
    (implies (and (member-equal bank '(:kc :vc)) (s14-progress-domain cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor) (consp (acl2::tp-get :plan sampled))
                  (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0))
      (and (equal re (if (and (equal age 0) (consp read-keys)) 1 0))
           (equal we (if (and retire (equal (car destination) bank)) 1 0))
           (implies (equal re 1)
             (and (equal (len read-keys) 1) (equal ra (s14-flat-address (car read-keys)))
                  (unsigned-byte-p 15 ra) (< ra 20480)))
           (implies (equal we 1)
             (and (equal wa (s14-flat-address destination))
                  (unsigned-byte-p 15 wa) (< wa 20480))))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-pre-head-cache-ports-read-and-write-exactly-the-decoded-sites-and-addresses
                 s03-a-released-cache-template-denotes-the-decoded-logical-keys
                 s03-a-progress-cursor-has-natural-cache-coordinates
                 s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-the-decoded-sampled-destination-is-the-numbered-site-destination
                 (:instance s03-the-same-decoded-cache-operand-indexes-produce-the-same-read-keys
                            (templates (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (right (acl2::s03-numbered-site-index-environment i j k ell pos))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-pre-head-cache-reference-address member-equal len
                                        car-cons cdr-cons (:e equal) (:e binary-+) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
