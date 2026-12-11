(in-package "SV")
(include-book "source-pre-head-cache-reference-keys"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-key-geometry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-ready-domain"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-ready-key-p (key cursor)
  (s03-cursor-requires-initialized-cache-key-p
   (if (eq (car key) :kc) 0 1) (nth 1 key) (nth 2 key) (nth 3 key) cursor))

(defund s03-cache-key-written-by-cursor-p (key cursor)
  (s03-ready-core-clock-stores-the-cache-key-p
   (if (eq (car key) :kc) 0 1) (nth 1 key) (nth 2 key) (nth 3 key) cursor))

(local (defthmd s03-a-running-cache-cursor-is-in-one-of-the-five-layers
  (implies (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
    (< ell 5))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-cache-copy-requires-a-defined-layer-time-and-coordinate
  (implies (and (s14-progress-domain (list 1 0 pc age i j k ell pos limit))
                (member-equal pc '(38 39)))
    (and (s03-pre-head-cache-logical-key-p (list :kc ell pos i))
         (s03-pre-head-cache-logical-key-p (list :vc ell pos i))
         (equal (if (member-equal (car (s14-progress-decode pc pos)) '(9 11)) 127 7) 7)))
  :hints (("Goal"
           :use (s03-a-pre-head-cache-copy-cursor-has-a-five-bit-lane-and-retires-at-age-seven
                 s03-a-running-cache-cursor-is-in-one-of-the-five-layers
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit))))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p len true-listp nth car-cons cdr-cons
                                        (:e zp) (:e binary-+) (:e equal) (:e member-equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-an-active-sampled-cache-read-selects-one-initialized-reference-key
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (key (list bank ell j (+ (* 8 (logtail 1 i)) k))))
    (implies (and (member-equal bank '(:kc :vc)) (s14-progress-domain cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98))
      (and (equal keys (if (equal pc (if (eq bank :kc) 43 51)) (list key) nil))
           (implies (consp keys)
             (and (s03-pre-head-cache-logical-key-p key) (s03-cache-ready-key-p key cursor))))))
  :hints (("Goal"
           :use (s03-the-selected-pre-head-template-has-the-numbered-site-arguments
                 s03-a-released-cache-template-denotes-the-decoded-logical-keys
                 s03-a-progress-cursor-has-natural-cache-coordinates
                 s03-a-running-cache-cursor-is-in-one-of-the-five-layers
                 (:instance s03-the-same-decoded-cache-operand-indexes-produce-the-same-read-keys
                            (templates (cddar (acl2::s03-sampled-decoded-instruction sampled)))
                            (left (cadr (acl2::s03-sampled-decoded-instruction sampled)))
                            (right (acl2::s03-numbered-site-index-environment i j k ell pos)))
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 stories260k-fit03-every-pre-head-cache-read-requires-an-initialized-logical-key)
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-ready-key-p s03-pre-head-cache-logical-key-p
                                        len true-listp nth car-cons cdr-cons member-equal
                                        (:e zp) (:e binary-+) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-the-cache-ready-set-admits-exactly-the-four-coordinate-store-key
  (implies (s03-pre-head-cache-logical-key-p key)
    (iff (s03-cache-key-written-by-cursor-p key (list 1 0 pc age i j k ell pos limit))
         (and (equal age 7) (equal pc (if (eq (car key) :kc) 38 39))
              (equal key (list (car key) ell pos i)))))
  :hints (("Goal"
           :use (s03-a-logical-cache-key-reconstructs-from-its-four-coordinates)
           :in-theory (union-theories '(s03-cache-key-written-by-cursor-p s03-ready-core-clock-stores-the-cache-key-p
                                        cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-the-sampled-reference-retires-exactly-the-cache-key-added-at-the-cursor
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (dst (acl2::tp-address (cadar decoded) (cadr decoded)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (s14-progress-domain cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled))
      (and (implies (equal (car key) (car dst)) (s03-pre-head-cache-logical-key-p dst))
           (iff (and retire (equal dst key)) (s03-cache-key-written-by-cursor-p key cursor)))))
  :hints (("Goal"
           :use (s03-the-decoded-sampled-destination-is-the-numbered-site-destination
                 s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 s03-a-progress-cursor-has-natural-cache-coordinates
                 s03-the-cache-copy-requires-a-defined-layer-time-and-coordinate
                 s03-the-cache-ready-set-admits-exactly-the-four-coordinate-store-key
                 (:instance s03-a-released-cache-template-denotes-the-decoded-logical-keys (bank (car key))))
           :cases ((eq (car key) :kc))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p len true-listp nth car-cons cdr-cons cons-equal
                                        member-equal (:e zp) (:e binary-+) (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
