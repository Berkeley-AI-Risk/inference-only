(in-package "SV")
(include-book "source-pre-head-cache-inactive-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defconst *s03-idle-cache-core-locals* '("rst_n" "busy" "cancel" "fault" "final_age")))
(local (defconst *s03-idle-cache-core-inputs* (s260-child-paths '("core") *s03-idle-cache-core-locals*)))
(local (defconst *s03-idle-cache-core-outputs* '(("core" . "live") ("core" . "store"))))
(local (defconst *s03-idle-cache-core-expressions*
  (append *s03-core-park-live-form*
          (list (list 'bitand (car *s03-core-park-live-form*) "final_age")))))

(local (defthmd s03-the-parked-and-reset-cache-gates-match-the-elaborated-core
  (s03-pre-probe-cut-p *s03-idle-cache-core-locals* *s03-idle-cache-core-inputs*
                      *s03-idle-cache-core-outputs* *s03-idle-cache-core-expressions*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-pre-probe-cut-p)) (theory 'minimal-theory))))))

(local (defthmd s03-a-zero-input-masks-an-arbitrary-four-state-word
  (and (equal (4vec-bitand word 0) 0) (equal (4vec-bitand 0 word) 0))
  :hints (("Goal" :in-theory (enable 4vec-bitand 3vec-bitand 4vec 2vec 2vec->val)))))

(local (defthmd s03-the-known-reset-or-busy-bit-masks-the-live-and-store-expressions
  (implies (or (equal rst 0) (equal busy 0))
    (equal (svexlist-eval *s03-idle-cache-core-expressions*
                          (list (cons "rst_n" rst) (cons "busy" busy) (cons "cancel" cancel)
                                (cons "fault" fault) (cons "final_age" final-age)))
           '(0 0)))
  :hints (("Goal"
           :in-theory (e/d (svexlist-eval svex-eval svex-apply svex-env-lookup svex-env-fix
                            s03-a-zero-input-masks-an-arbitrary-four-state-word)
                           (4vec-bitand 4vec-bitnot))))))

(local (defthmd s03-the-reset-and-busy-cache-cuts-use-the-measured-five-core-words
  (and (equal (pairlis$ *s03-idle-cache-core-locals* (s03-measured-paths *s03-idle-cache-core-inputs* pre))
              (list (cons "rst_n" (s03-head-contact "rst_n" pre))
                    (cons "busy" (s03-head-contact "busy" pre))
                    (cons "cancel" (s03-head-contact "cancel" pre))
                    (cons "fault" (s03-head-contact "fault" pre))
                    (cons "final_age" (s03-head-contact "final_age" pre))))
       (equal (s03-measured-paths *s03-idle-cache-core-outputs* pre)
              (list (s03-head-contact "live" pre) (s03-head-contact "store" pre))))
  :hints (("Goal" :in-theory (e/d (s03-measured-paths s03-head-contact)
                                 (svex-env-lookup))))))

(defthmd s03-zero-measured-core-busy-or-reset-inhibits-its-live-and-store-contacts
  (let ((pre (mv-nth 1 (s03-work-edge env))))
    (implies (or (equal (s03-head-contact "busy" pre) 0)
                 (equal (s03-head-contact "rst_n" pre) 0))
      (and (equal (s03-head-contact "live" pre) 0)
           (equal (s03-head-contact "store" pre) 0))))
  :hints (("Goal"
           :use (s03-the-parked-and-reset-cache-gates-match-the-elaborated-core
                 (:instance s03-checked-pre-probe-cut-denotes-observed-values
                            (locals *s03-idle-cache-core-locals*) (inputs *s03-idle-cache-core-inputs*)
                            (outputs *s03-idle-cache-core-outputs*) (expressions *s03-idle-cache-core-expressions*))
                 (:instance s03-the-reset-and-busy-cache-cuts-use-the-measured-five-core-words
                            (pre (mv-nth 1 (s03-work-edge env))))
                 (:instance s03-the-known-reset-or-busy-bit-masks-the-live-and-store-expressions
                            (rst (s03-head-contact "rst_n" (mv-nth 1 (s03-work-edge env))))
                            (busy (s03-head-contact "busy" (mv-nth 1 (s03-work-edge env))))
                            (cancel (s03-head-contact "cancel" (mv-nth 1 (s03-work-edge env))))
                            (fault (s03-head-contact "fault" (mv-nth 1 (s03-work-edge env))))
                            (final-age (s03-head-contact "final_age" (mv-nth 1 (s03-work-edge env))))))
           :in-theory (union-theories '(cons-equal car-cons cdr-cons) (theory 'minimal-theory))
           :do-not-induct t)))

(defthm stories260k-fit03-the-parked-core-and-sampled-reset-preserve-all-physical-cache-bits
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment prior pin common)))
       ((mv after & &) (s03-configured-source-edge prior pin common)))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 15 address) (unsigned-byte-p 4 bit)
                  (or (equal (s03-head-contact "busy" pre) 0) (equal (s03-head-contact "rst_n" pre) 0)))
      (equal (s03-cache-flat-saved-bit bank address bit after)
             (s03-cache-flat-saved-bit bank address bit prior))))
  :hints (("Goal"
           :use ((:instance s03-zero-measured-core-busy-or-reset-inhibits-its-live-and-store-contacts
                            (env (s03-source-edge-environment prior pin (s260-source-configuration))))
                 stories260k-fit03-all-cache-data-bits-hold-on-a-source-clock-with-live-and-store-disabled)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))
  :rule-classes nil)
