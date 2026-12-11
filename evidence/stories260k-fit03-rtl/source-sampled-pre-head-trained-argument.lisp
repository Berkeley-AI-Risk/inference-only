(in-package "SV")
(include-book "source-trained-weight-intake"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-reference-transaction"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))
(local (value-triple (acl2::tshell-ensure)))
(local (defattach fgl::fgl-satlink-config s14-checked-config))

(local (defthmd s03-the-trained-weight-sites-use-the-second-numbered-operand
  (b* ((operands (cddr (nth pc *s14-pc-insns*)))
       (template (nth 1 operands))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos))
       (key (s03-pre-head-trained-weight-key pc i j ell token)))
    (implies (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
                  (natp i) (natp j) (natp ell)
                  (implies (equal pc 94) (equal ell 0)))
      (and (< 1 (len operands)) (consp template)
           (equal (acl2::tp-address template indexes) key))))
  :hints (("Goal"
           :in-theory (enable s03-pre-head-trained-weight-key acl2::s03-numbered-site-index-environment
                              acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get assoc-equal pairlis$)
           :do-not-induct t))))

(local (make-event
  (cons 'progn
    (loop$ for site in '(6 11 15 19 54 63 68 72 85 94) collect
      (let ((name (acl2::packn-pos (list 's03-valid-trained-coordinate-at-site- site)
                                 's03-pre-head-trained-weight-key)))
        `(fgl::def-fgl-thm ,name
           (b* ((cursor (list 1 0 ,site age i j k ell pos limit))
                (key (s03-pre-head-trained-weight-key ,site i j ell nil)))
             (implies (and (unsigned-byte-p 7 age)
                           (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                           (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                           (s14-progress-domain cursor))
               (and ,(if (equal site 94) '(equal ell 0) t)
                    (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))))
           :rule-classes nil))))))

(local (defthm s03-the-trained-weight-sites-have-valid-reference-coordinates
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (key (s03-pre-head-trained-weight-key pc i j ell token)))
    (implies (and (unsigned-byte-p 7 age)
                  (unsigned-byte-p 10 i) (unsigned-byte-p 10 j) (unsigned-byte-p 10 k)
                  (unsigned-byte-p 3 ell) (unsigned-byte-p 7 pos) (unsigned-byte-p 7 limit)
                  (s14-progress-domain cursor) (member-equal pc '(6 11 15 19 54 63 68 72 85 94)))
      (and (implies (equal pc 94) (equal ell 0))
           (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))))
  :hints (("Goal"
           :cases ((equal pc 6) (equal pc 11) (equal pc 15) (equal pc 19) (equal pc 54)
                   (equal pc 63) (equal pc 68) (equal pc 72) (equal pc 85) (equal pc 94))
           :use (s03-valid-trained-coordinate-at-site-6 s03-valid-trained-coordinate-at-site-11
                 s03-valid-trained-coordinate-at-site-15 s03-valid-trained-coordinate-at-site-19
                 s03-valid-trained-coordinate-at-site-54 s03-valid-trained-coordinate-at-site-63
                 s03-valid-trained-coordinate-at-site-68 s03-valid-trained-coordinate-at-site-72
                 s03-valid-trained-coordinate-at-site-85 s03-valid-trained-coordinate-at-site-94)
           :in-theory (union-theories '(member-equal s03-pre-head-trained-weight-key nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-training-sites-are-below-the-head
  (implies (member-equal pc '(6 11 15 19 54 63 68 72 85 94)) (< pc 98))
  :hints (("Goal" :in-theory (enable member-equal)))))

(local (defthm s03-the-reached-trained-weight-key-fits-the-ROM-and-its-coordinates-are-natural
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (key (s03-pre-head-trained-weight-key pc i j ell token)))
    (implies (and (s14-progress-domain cursor) (member-equal pc '(6 11 15 19 54 63 68 72 85 94)))
      (and (natp i) (natp j) (natp ell)
           (implies (equal pc 94) (equal ell 0))
           (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key)))))
  :hints (("Goal"
           :use (s03-the-trained-weight-sites-have-valid-reference-coordinates
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(unsigned-byte-p integer-range-p natp true-listp len nth
                                        car-cons cdr-cons (:e zp) (:e expt) (:e <) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil))

(local (defthmd s03-the-second-decoded-trained-operand-resolves-to-the-physical-ROM-key
  (b* ((operands (cddar decoded))
       (template (nth 1 operands))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and (member-equal pc '(6 11 15 19 54 63 68 72 85 94))
                  (natp i) (natp j) (natp ell) (implies (equal pc 94) (equal ell 0))
                  (equal (car decoded) (nth pc *s14-pc-insns*))
                  (acl2::s03-normalized-reference-index-environments-agree-p (cadr decoded) indexes))
      (and (< 1 (len operands)) (consp template)
           (equal (acl2::tp-address template (cadr decoded))
                  (s03-pre-head-trained-weight-key pc i j ell token)))))
  :hints (("Goal"
           :use (s03-the-trained-weight-sites-use-the-second-numbered-operand
                 (:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::left (cadr decoded))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::address (nth 1 (cddar decoded)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-the-second-sampled-argument-evaluates-the-resolved-trained-key
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (args (cddar decoded))
       (template (nth 1 args)))
    (implies (and (< 1 (len args)) (consp template)
                  (equal (acl2::tp-address template (cadr decoded)) key))
      (equal (nth 1 (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
             (list key (acl2::tp-read key (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled))))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::sampled sampled) (acl2::rom rom) (acl2::arg 1)))
           :in-theory (union-theories '((:e natp) (:e equal)) (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthm s03-a-reached-pre-head-trained-weight-is-the-second-argument-of-the-sampled-reference-transaction
  (b* ((rom (acl2::stories260k-fixed-rom))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (key (s03-pre-head-trained-weight-key pc i j ell token))
       (value (acl2::tp-read key (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled)))
       (transaction (acl2::s03-sampled-decoded-transaction rom sampled)))
    (implies (and (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled))
                  (member-equal pc '(6 11 15 19 54 63 68 72 85 94)))
      (and (implies (equal pc 94) (equal ell 0))
           (s03-trained-weight-coordinate-p (cadr key) (nth 2 key) (nth 3 key) (nth 4 key))
           (< 1 (len operands))
           (equal (nth 1 (cadr transaction)) (list key value)))))
  :hints (("Goal"
           :use (s03-training-sites-are-below-the-head
                 s03-the-reached-trained-weight-key-fits-the-ROM-and-its-coordinates-are-natural
                 (:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-the-second-decoded-trained-operand-resolves-to-the-physical-ROM-key
                            (decoded (acl2::s03-sampled-decoded-instruction sampled)))
                 (:instance s03-the-second-sampled-argument-evaluates-the-resolved-trained-key
                            (rom (acl2::stories260k-fixed-rom))
                            (key (s03-pre-head-trained-weight-key pc i j ell token))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))
  :rule-classes nil)
