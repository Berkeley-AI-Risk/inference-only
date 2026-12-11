(in-package "SV")
(include-book "source-pre-head-reference-selected-word"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-instruction-arguments"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)
(include-book "../stage-47/reached-product-source-widths/reached-product-source-widths" :dir :fit14-source-library
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

; These are the operand positions with narrower DSP lanes than their source
; registers. Each entry carries the physical lane width and original RAM key.
(defund s03-product-exceptional-operand (pc arg i j)
  (cond ((and (member-equal pc '(4 61 92)) (equal arg 1)) '(47 :ss))
        ((and (member-equal pc '(7 64 81 95)) (equal arg 0)) '(47 :a))
        ((and (equal pc 54) (equal arg 2)) (list 16 :att j))
        ((and (equal pc 85) (equal arg 2)) (list 16 :gate j))
        ((and (equal pc 78) (equal arg 1)) (list 33 :up i))
        ((and (equal pc 79) (equal arg 0)) '(47 :b))
        ((and (equal pc 79) (equal arg 1)) '(33 :a))
        (t nil)))

(local (defthmd s03-an-exceptional-product-slot-resolves-to-the-listed-reference-ram-key
  (b* ((entry (s03-product-exceptional-operand pc arg i j))
       (operands (cddr (nth pc *s14-pc-insns*)))
       (template (nth arg operands))
       (indexes (acl2::s03-numbered-site-index-environment i j k ell pos)))
    (implies (and entry (natp i) (natp j))
      (and (natp arg) (< arg (len operands)) (consp template)
           (equal (acl2::tp-address template indexes) (cdr entry))
           (consp (cdr entry))
           (not (equal (cadr entry) :rom)))))
  :hints (("Goal"
           :cases ((equal pc 4) (equal pc 61) (equal pc 92) (equal pc 7) (equal pc 64) (equal pc 81)
                   (equal pc 95) (equal pc 54) (equal pc 85) (equal pc 78) (equal pc 79))
           :in-theory (e/d (s03-product-exceptional-operand acl2::s03-numbered-site-index-environment
                            acl2::tp-address acl2::tp-indices acl2::tp-index acl2::tp-get)
                           (acl2::tp-read))
           :do-not-induct t))))

(local (defthmd s03-a-named-numbered-argument-can-be-found-by-its-key
  (implies (and (natp arg) (consp key) (equal (nth arg args) (list key value)))
    (assoc-equal key args))
  :hints (("Goal" :induct (nth arg args) :in-theory (enable nth assoc-equal)))))

(local (defthmd s03-the-numbered-argument-and-key-lookup-read-the-same-sampled-word
  (b* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
       (operands (cddar decoded))
       (template (nth arg operands))
       (key (acl2::tp-address template (cadr decoded)))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and (natp arg) (< arg (len operands)) (consp template) (consp key)
                  (not (equal (car key) :rom)))
      (and (assoc-equal key args)
           (equal (cadr (assoc-equal key args)) (cadr (nth arg args))))))
  :hints (("Goal"
           :use ((:instance acl2::s03-the-sampled-reference-transaction-evaluates-each-declared-argument-in-order
                            (acl2::arg arg) (acl2::rom rom) (acl2::sampled sampled))
                 (:instance s03-a-named-numbered-argument-can-be-found-by-its-key
                            (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (key (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                  (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (value (acl2::tp-read
                                     (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                       (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                                     (acl2::tp-get :ram sampled) rom (acl2::tp-get :tape sampled))))
                 (:instance s03-a-selected-non-rom-transaction-argument-is-the-intended-reference-read
                            (decoded (acl2::s03-sampled-decoded-instruction sampled))
                            (key (acl2::tp-address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                                                  (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (ram (acl2::tp-get :ram sampled)) (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(acl2::s03-sampled-decoded-transaction car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-original-computational-product-width-bounds-the-selected-exceptional-word
  (b* ((entry (s03-product-exceptional-operand pc arg i j))
       (word (acl2::tp-read (cdr entry) ram rom tape)))
    (implies (and entry (acl2::m5dp-product-source-cells-fit-p pc i j ram rom tape))
      (signed-byte-p (car entry) word)))
  :hints (("Goal"
           :in-theory (e/d (s03-product-exceptional-operand acl2::m5dp-product-source-cells-fit-p member-equal)
                           (acl2::tp-read))
           :do-not-induct t))))

(local (defthmd s03-a-running-product-site-has-natural-array-coordinates
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (and (natp i) (natp j)))
  :hints (("Goal"
           :use ((:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(len nth car-cons cdr-cons unsigned-byte-p integer-range-p natp
                                        (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-active-sampled-transaction-satisfies-the-narrower-product-lane-widths
  (b* ((rom (acl2::stories260k-fixed-rom))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (entry (s03-product-exceptional-operand pc arg i j))
       (args (cadr (acl2::s03-sampled-decoded-transaction rom sampled))))
    (implies (and entry (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (signed-byte-p (car entry) (cadr (nth arg args)))))
  :hints (("Goal"
           :use ((:instance s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                            (rom (acl2::stories260k-fixed-rom)))
                 m5d-running-hardware-has-the-source-coordinate
                 s03-a-running-product-site-has-natural-array-coordinates
                 s03-an-exceptional-product-slot-resolves-to-the-listed-reference-ram-key
                 (:instance acl2::m5dp-the-original-computational-prefix-satisfies-all-eleven-product-source-widths
                            (acl2::pc pc) (acl2::age age) (acl2::i i) (acl2::j j) (acl2::k k)
                            (acl2::ell ell) (acl2::pos pos) (acl2::limit limit) (acl2::tape (acl2::tp-get :tape sampled)))
                 (:instance acl2::s03-equal-reference-coordinates-resolve-the-same-reference-address
                            (acl2::left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (acl2::right (acl2::s03-numbered-site-index-environment i j k ell pos))
                            (acl2::address (nth arg (cddar (acl2::s03-sampled-decoded-instruction sampled)))))
                 (:instance s03-the-numbered-argument-and-key-lookup-read-the-same-sampled-word
                            (rom (acl2::stories260k-fixed-rom)))
                 (:instance s03-a-selected-sampled-memory-key-reads-the-word-from-the-fresh-fitted-prefix
                            (rom (acl2::stories260k-fixed-rom))
                            (key (cdr (s03-product-exceptional-operand pc arg i j))))
                 (:instance s03-the-original-computational-product-width-bounds-the-selected-exceptional-word
                            (rom (acl2::stories260k-fixed-rom))
                            (ram (acl2::m5d-computational-prefix-at-site
                                    pc (acl2::m5d-pc-index pc ell pos i j k)
                                    ell pos (acl2::stories260k-fixed-rom) (acl2::tp-get :tape sampled)))
                            (tape (acl2::tp-get :tape sampled))))
           :in-theory (union-theories '(s03-sampled-source-cursor-aligned-p
                                        natp car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
