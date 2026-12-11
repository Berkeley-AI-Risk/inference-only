(in-package "SV")
(include-book "source-pre-head-cache-flat-address"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-key-geometry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-reference-keys"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-cache-bit-matches-reference-ram-p (key bit saved ram)
  (equal (s03-cache-flat-saved-bit (car key) (s14-flat-address key) bit saved)
         (4vec-part-select bit 1 (acl2::tp-read key ram nil nil))))

(local (defthmd s03-the-addressed-cache-bit-write-and-the-logical-store-select-the-same-key
  (implies (and (s03-pre-head-cache-logical-key-p key)
                (implies (and retire (equal (car key) (car dest))) (s03-pre-head-cache-logical-key-p dest))
                (equal we (if (and retire (equal (car key) (car dest))) 1 0))
                (implies (equal we 1) (equal wa (s14-flat-address dest))))
    (iff (and (equal we 1) (equal wa (s14-flat-address key)))
         (and retire (equal key dest))))
  :hints (("Goal"
           :use ((:instance s03-a-logical-cache-key-fits-in-the-physical-address-and-its-bank-distinguishes-it
                            (other dest)))
           :in-theory (union-theories '(iff (:e equal)) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-active-sampled-decoder-resolves-a-proper-memory-address
  (let* ((decoded (acl2::s03-sampled-decoded-instruction sampled))
         (target (acl2::tp-address (cadar decoded) (cadr decoded))))
    (and (consp target) (true-listp target)))
  :hints (("Goal" :in-theory (enable acl2::tp-address acl2::tp-indices)))))

(local (defthmd s03-a-sampled-core-clock-advances-the-reference-bit-exactly-at-its-cache-store
  (b* (((mv model & &) (acl2::ts-core-clock rom sampled))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (dst (acl2::tp-address (cadar decoded) (cadr decoded)))
       (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
       (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled)))
    (implies (and (s03-pre-head-cache-logical-key-p key)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled))
      (equal (acl2::tp-read key (acl2::tp-get :ram model) nil nil)
             (if (and retire (equal key dst)) (ifix value)
               (acl2::tp-read key (acl2::tp-get :ram sampled) nil nil)))))
  :hints (("Goal"
           :use ((:instance acl2::stories260k-fit03-the-sampled-reference-ram-changes-only-at-the-decoded-retirement-with-the-current-transaction
                            (acl2::rom rom) (acl2::engine sampled))
                 s03-the-active-sampled-decoder-resolves-a-proper-memory-address
                 (:instance s03-a-reference-cache-read-changes-exactly-when-its-key-is-written
                            (dest (acl2::tp-address (cadar (acl2::s03-sampled-decoded-instruction sampled))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))
                            (ram (acl2::tp-get :ram sampled))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(defthm stories260k-fit03-a-matched-sampled-retirement-preserves-or-establishes-agreement-at-each-cache-bit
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
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (< pc 98)
                  (equal (car pin) 1) (equal (s03-head-contact "cancel" pre) 0)
                  (acl2::s03-sampled-latched-transaction-matches-p rom sampled)
                  (implies (and retire (equal (car dst) (car key)))
                    (and (s03-pre-head-cache-logical-key-p dst)
                         (equal (s03-head-contact "result" pre) (loghead 64 value))))
                  (or (and retire (equal key dst))
                      (s03-cache-bit-matches-reference-ram-p key bit prior (acl2::tp-get :ram sampled))))
      (s03-cache-bit-matches-reference-ram-p key bit after (acl2::tp-get :ram model))))
  :hints (("Goal"
           :use (s03-the-sampled-and-source-pre-head-retirement-clocks-agree
                 (:instance stories260k-fit03-the-released-pre-head-cache-controls-address-the-active-sampled-instruction-keys
                            (bank (car key)) (common (s260-source-configuration)))
                 (:instance s03-the-addressed-cache-bit-write-and-the-logical-store-select-the-same-key
                            (retire (acl2::s03-reference-clock-retires-instruction-p rom sampled))
                            (dest (acl2::tp-address (cadar (acl2::s03-sampled-decoded-instruction sampled))
                                                   (cadr (acl2::s03-sampled-decoded-instruction sampled))))
                            (we (caddr (s03-pre-head-cache-controls (car key)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (wa (cadddr (s03-pre-head-cache-controls (car key)
                                  (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))))))
                 (:instance s03-a-logical-cache-key-fits-in-the-physical-address-and-its-bank-distinguishes-it (other key))
                 (:instance stories260k-fit03-a-cache-clock-frames-other-flat-addresses-and-reads-the-old-addressed-bit
                            (bank (car key)) (address (s14-flat-address key)) (pins pin))
                 s03-a-sampled-core-clock-advances-the-reference-bit-exactly-at-its-cache-store
                 (:instance s03-the-encoded-physical-result-has-the-reference-bits-at-cache-width
                            (value (cadddr (acl2::s03-sampled-decoded-transaction rom sampled)))))
           :in-theory (union-theories '(s03-cache-bit-matches-reference-ram-p s03-pre-head-cache-logical-key-p
                                        bitp (:e equal) (:e bitp) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
