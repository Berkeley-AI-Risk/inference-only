(in-package "SV")
(include-book "source-pre-head-cache-bit-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-reference-readiness"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-simple-hold-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defun-sk s03-initialized-cache-matches-reference-p (cursor saved ram)
  (forall (key bit)
    (implies (and (s03-pre-head-cache-logical-key-p key) (unsigned-byte-p 4 bit)
                  (s03-cache-ready-key-p key cursor))
      (s03-cache-bit-matches-reference-ram-p key bit saved ram))))
(in-theory (disable s03-initialized-cache-matches-reference-p
                    s03-initialized-cache-matches-reference-p-necc))

(defthmd s03-the-logical-cache-ready-keys-grow-only-by-the-actual-sampled-store
  (b* ((cursor (list 1 0 pc age i j k ell pos limit))
       (after (cadr (s14-progress-row cursor 91)))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (dst (acl2::tp-address (cadar decoded) (cadr decoded)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (s14-progress-domain cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled))
      (iff (s03-cache-ready-key-p key after)
           (or (s03-cache-ready-key-p key cursor) (and retire (equal key dst))))))
  :hints (("Goal"
           :use (s03-the-sampled-reference-retires-exactly-the-cache-key-added-at-the-cursor
                 s03-a-progress-cursor-has-natural-cache-coordinates
                 (:instance s03-a-progress-cursor-has-the-canonical-word-widths
                            (cursor (list 1 0 pc age i j k ell pos limit)))
                 (:instance stories260k-fit03-the-running-cache-domain-extends-only-by-the-retiring-logical-cache-key
                            (bank (if (eq (car key) :kc) 0 1))
                            (layer (nth 1 key)) (time (nth 2 key)) (coord (nth 3 key))))
           :in-theory (union-theories '(s03-cache-ready-key-p s03-cache-key-written-by-cursor-p
                                        s03-pre-head-cache-logical-key-p (:e bitp) (:e equal)
                                        len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthmd s03-a-released-cache-clock-maintains-agreement-for-each-ready-key-and-bit
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       ((mv model & &) (acl2::ts-core-clock rom sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (dst (acl2::tp-address (cadar decoded) (cadr decoded)))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (unsigned-byte-p 4 bit)
                  (s03-cache-ready-key-p key (s03-pre-head-saved-cursor after))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (implies (and retire (member-equal (car dst) '(:kc :vc)))
                    (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (s03-cache-bit-matches-reference-ram-p key bit after (acl2::tp-get :ram model))))
  :hints (("Goal"
           :use (s03-the-logical-cache-ready-keys-grow-only-by-the-actual-sampled-store
                 s03-the-sampled-reference-retires-exactly-the-cache-key-added-at-the-cursor
                 (:instance s03-initialized-cache-matches-reference-p-necc
                            (cursor (list 1 0 pc age i j k ell pos limit))
                            (saved prior) (ram (acl2::tp-get :ram sampled)))
                 stories260k-fit03-a-matched-sampled-retirement-preserves-or-establishes-agreement-at-each-cache-bit
                 (:instance stories260k-fit03-a-released-pre-head-clock-with-quiet-engine-checks-advances-the-shared-working-cursor
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration))))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p member-equal
                                        len true-listp nth car-cons cdr-cons (:e zp) (:e binary-+) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-a-released-matching-sampled-core-clock-maintains-physical-agreement-for-all-ready-cache-keys
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common))
       ((mv model & &) (acl2::ts-core-clock rom sampled))
       (cursor (list 1 0 pc age i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (dst (acl2::tp-address (cadar decoded) (cadr decoded)))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (implies (and (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "rst_n" pre) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (equal (s03-measured-paths *s03-head-fault-output-paths* pre) '(0 0))
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (implies (and retire (member-equal (car dst) '(:kc :vc)))
                    (equal (s03-head-contact "result" pre) (loghead 64 value)))
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (s03-initialized-cache-matches-reference-p (s03-pre-head-saved-cursor after) after (acl2::tp-get :ram model))))
  :hints (("Goal"
           :use ((:instance s03-a-released-cache-clock-maintains-agreement-for-each-ready-key-and-bit
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                   (s03-pre-head-saved-cursor
                                    (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                                   (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))
                                   (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled))))))
                            (bit (mv-nth 1 (s03-initialized-cache-matches-reference-p-witness
                                   (s03-pre-head-saved-cursor
                                    (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                                   (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))
                                   (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled))))))))
           :expand ((s03-initialized-cache-matches-reference-p
                     (s03-pre-head-saved-cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))))
                     (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration)))
                     (acl2::tp-get :ram (mv-nth 0 (acl2::ts-core-clock rom sampled)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
