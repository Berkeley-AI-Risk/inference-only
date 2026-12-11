(in-package "SV")
(include-book "source-pre-head-cache-idle-frame"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-invariant-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-idle-cache-matches-reference-p (cached saved ram)
  (s03-initialized-cache-matches-reference-p (list 1 0 0 0 0 0 0 0 cached cached) saved ram))

(local (defthmd s03-the-cold-cursor-cannot-require-any-logical-cache-key
  (implies (s03-pre-head-cache-logical-key-p key)
    (not (s03-cache-ready-key-p key (list 1 0 0 0 0 0 0 0 0 limit))))
  :hints (("Goal"
           :use ((:instance s03-a-cached-request-starts-with-just-its-previously-cached-cache-keys
                            (bank (if (eq (car key) :kc) 0 1)) (layer (nth 1 key))
                            (time (nth 2 key)) (coord (nth 3 key)) (cached 0)))
           :in-theory (enable s03-pre-head-cache-logical-key-p s03-cache-ready-key-p
                              unsigned-byte-p integer-range-p natp)
           :do-not-induct t))))

(defthmd s03-a-zero-cache-count-needs-no-assumptions-on-old-physical-or-reference-cache-contents
  (s03-idle-cache-matches-reference-p 0 saved ram)
  :hints (("Goal"
           :use ((:instance s03-the-cold-cursor-cannot-require-any-logical-cache-key
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                            '(1 0 0 0 0 0 0 0 0 0) saved ram)))
                            (limit 0)))
           :expand ((s03-initialized-cache-matches-reference-p '(1 0 0 0 0 0 0 0 0 0) saved ram))
           :in-theory (union-theories '(s03-idle-cache-matches-reference-p) (theory 'minimal-theory))
           :do-not-induct t)))

(local (defthmd s03-a-parked-source-clock-preserves-the-matching-bit-of-every-valid-cache-key
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common)))
    (implies (and (s03-pre-head-cache-logical-key-p key) (unsigned-byte-p 4 bit)
                  (or (equal (s03-head-contact "busy" pre) 0) (equal (s03-head-contact "rst_n" pre) 0))
                  (s03-cache-bit-matches-reference-ram-p key bit prior ram))
      (s03-cache-bit-matches-reference-ram-p key bit after ram)))
  :hints (("Goal"
           :use ((:instance s03-a-logical-cache-key-fits-in-the-physical-address-and-its-bank-distinguishes-it (other key))
                 (:instance stories260k-fit03-the-parked-core-and-sampled-reset-preserve-all-physical-cache-bits
                            (bank (car key)) (address (s14-flat-address key))))
           :in-theory (union-theories '(s03-pre-head-cache-logical-key-p s03-cache-bit-matches-reference-ram-p)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common)))
    (implies (and (or (equal (s03-head-contact "busy" pre) 0) (equal (s03-head-contact "rst_n" pre) 0))
                  (s03-initialized-cache-matches-reference-p cursor prior ram))
      (s03-initialized-cache-matches-reference-p cursor after ram)))
  :hints (("Goal"
           :expand ((s03-initialized-cache-matches-reference-p
                     cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) ram))
           :use ((:instance s03-initialized-cache-matches-reference-p-necc
                            (saved prior)
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                   cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) ram)))
                            (bit (mv-nth 1 (s03-initialized-cache-matches-reference-p-witness
                                   cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) ram))))
                 (:instance s03-a-parked-source-clock-preserves-the-matching-bit-of-every-valid-cache-key
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                   cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) ram)))
                            (bit (mv-nth 1 (s03-initialized-cache-matches-reference-p-witness
                                   cursor (mv-nth 0 (s03-configured-source-edge prior pin (s260-source-configuration))) ram)))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))

(local (defthmd s03-only-the-cached-count-determines-which-keys-are-required-on-entry
  (implies (and (natp cached) (s03-idle-cache-matches-reference-p cached saved ram))
    (s03-initialized-cache-matches-reference-p (list 1 0 0 0 0 0 0 0 cached limit) saved ram))
  :hints (("Goal"
           :expand ((s03-initialized-cache-matches-reference-p (list 1 0 0 0 0 0 0 0 cached limit) saved ram))
           :use ((:instance s03-initialized-cache-matches-reference-p-necc
                            (cursor (list 1 0 0 0 0 0 0 0 cached cached))
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                            (list 1 0 0 0 0 0 0 0 cached limit) saved ram)))
                            (bit (mv-nth 1 (s03-initialized-cache-matches-reference-p-witness
                                            (list 1 0 0 0 0 0 0 0 cached limit) saved ram)))))
           :in-theory (union-theories '(s03-idle-cache-matches-reference-p s03-cache-ready-key-p
                                        s03-cursor-requires-initialized-cache-key-p
                                        car-cons cdr-cons (:e <) (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-opening-the-sampled-reference-plan-preserves-its-ram
  (equal (acl2::tp-get :ram (acl2::m5d-start-engine plan owner idle))
         (acl2::tp-get :ram idle))
  :hints (("Goal" :in-theory (enable acl2::m5d-start-engine acl2::tp-get acl2::tp-set assoc-equal)))))

(local (defthmd s03-the-reference-cached-count-is-normalized-to-a-natural
  (natp (nfix cached))
  :hints (("Goal" :in-theory (enable natp nfix)))))

(defthm stories260k-fit03-an-accepted-warm-or-cold-source-step-begins-with-matching-required-cache-bits
  (b* ((common (s260-source-configuration))
       ((mv next pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       (tape (acl2::tp-get :tape idle))
       (cached (nfix (acl2::tp-get :cached idle)))
       (limit (1- (len tape)))
       (sampled (acl2::m5d-start-engine (acl2::ts-core-plan cached tape) owner idle)))
    (implies (and (s03-idle-core-accepts-the-measured-launch-p pre)
                  (equal (s03-core-saved-fault prior) 0)
                  (unsigned-byte-p 7 cached) (unsigned-byte-p 7 limit) (<= cached limit)
                  (equal (s03-head-contact "first_pos" pre) cached)
                  (equal (s03-head-contact "last_pos" pre) limit)
                  (s03-idle-cache-matches-reference-p cached prior (acl2::tp-get :ram idle)))
      (s03-initialized-cache-matches-reference-p
       (s03-pre-head-saved-cursor next) next (acl2::tp-get :ram sampled))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-an-accepted-launch-saves-the-full-working-cursor-at-the-requested-tape-prefix
                            (pins pin) (common (s260-source-configuration)) (first (nfix (acl2::tp-get :cached idle)))
                            (lastp (1- (len (acl2::tp-get :tape idle)))))
                 (:instance s03-the-reference-cached-count-is-normalized-to-a-natural
                            (cached (acl2::tp-get :cached idle)))
                 (:instance s03-only-the-cached-count-determines-which-keys-are-required-on-entry
                            (saved prior) (cached (nfix (acl2::tp-get :cached idle))) (ram (acl2::tp-get :ram idle))
                            (limit (1- (len (acl2::tp-get :tape idle)))))
                 (:instance s03-a-parked-source-clock-preserves-all-previously-required-cache-bits
                            (cursor (list 1 0 0 0 0 0 0 0 (nfix (acl2::tp-get :cached idle))
                                          (1- (len (acl2::tp-get :tape idle)))))
                            (ram (acl2::tp-get :ram idle)))
                 (:instance s03-physical-work-and-configured-clocks-have-the-same-saved-successor
                            (pins pin) (common (s260-source-configuration)))
                 (:instance s03-opening-the-sampled-reference-plan-preserves-its-ram
                            (plan (acl2::ts-core-plan (nfix (acl2::tp-get :cached idle)) (acl2::tp-get :tape idle)))))
           :in-theory (union-theories '(s03-idle-core-accepts-the-measured-launch-p s03-measured-paths s03-head-contact
                                        (:e s260-child-paths) (:e svar) cons-equal car-cons cdr-cons (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)

(local (defthmd s03-each-key-required-by-the-next-idle-cache-count-is-ready-at-the-output-head
  (implies (and (natp pos) (<= 90 pc) (s03-pre-head-cache-logical-key-p key)
                (s03-cache-ready-key-p key (list 1 0 0 0 0 0 0 0 (1+ pos) (1+ pos))))
    (s03-cache-ready-key-p key (list 1 0 pc age i j k ell pos limit)))
  :hints (("Goal"
           :in-theory (enable s03-cache-ready-key-p s03-cursor-requires-initialized-cache-key-p
                              s03-pre-head-cache-logical-key-p unsigned-byte-p integer-range-p)
           :do-not-induct t))))

(defthmd s03-the-completed-positions-at-the-output-head-satisfy-the-next-idle-cache-count
  (implies (and (natp pos) (<= 90 pc)
                (s03-initialized-cache-matches-reference-p (list 1 0 pc age i j k ell pos limit) saved ram))
    (s03-idle-cache-matches-reference-p (1+ pos) saved ram))
  :hints (("Goal"
           :expand ((s03-initialized-cache-matches-reference-p (list 1 0 0 0 0 0 0 0 (1+ pos) (1+ pos)) saved ram))
           :use ((:instance s03-each-key-required-by-the-next-idle-cache-count-is-ready-at-the-output-head
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                            (list 1 0 0 0 0 0 0 0 (1+ pos) (1+ pos)) saved ram))))
                 (:instance s03-initialized-cache-matches-reference-p-necc
                            (cursor (list 1 0 pc age i j k ell pos limit))
                            (key (mv-nth 0 (s03-initialized-cache-matches-reference-p-witness
                                            (list 1 0 0 0 0 0 0 0 (1+ pos) (1+ pos)) saved ram)))
                            (bit (mv-nth 1 (s03-initialized-cache-matches-reference-p-witness
                                            (list 1 0 0 0 0 0 0 0 (1+ pos) (1+ pos)) saved ram)))))
           :in-theory (union-theories '(s03-idle-cache-matches-reference-p) (theory 'minimal-theory))
           :do-not-induct t)))
