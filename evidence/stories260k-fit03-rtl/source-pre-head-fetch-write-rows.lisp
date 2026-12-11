(in-package "SV")
(include-book "source-pre-head-fetch-write-gates"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-zero-write-strobes-yield-no-local-core-write-rows
  (implies (s03-all-observed-pins-zero-p (s03-local-bank-write-enable-paths banks) pre)
    (equal (s260-local-bank-rows banks t pre post) nil))
  :hints (("Goal"
           :induct (s03-local-bank-write-enable-paths banks)
           :in-theory (e/d (s260-local-bank-rows s03-local-bank-write-enable-paths
                            s03-all-observed-pins-zero-p s260-core-pin s260-scalar-write-gate s260-observed-lane)
                           (s260-pin s260-address-from-pins s260-pin-word))))))

(local (defthmd s03-all-zero-ports-are-a-zero-valued-vector-with-at-least-one-field
  (implies (and (consp paths) (s03-all-observed-pins-zero-p paths pre))
    (and (consp (s260-port-values paths pre))
         (equal (remove-equal 0 (s260-port-values paths pre)) nil)))
  :hints (("Goal" :induct (len paths)
           :in-theory (e/d (s03-all-observed-pins-zero-p s260-port-values s260-pin remove-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-no-cache-write-row-when-all-of-its-plane-enables-are-zero
  (let ((gates (s260-bank-plane-ports 16 unit half '("CEA"))))
    (implies (and (consp gates) (s03-all-observed-pins-zero-p gates pre))
      (equal (s260-kv-half-row bank unit half t pre post) nil)))
  :hints (("Goal"
           :use ((:instance s03-all-zero-ports-are-a-zero-valued-vector-with-at-least-one-field
                            (paths (s260-bank-plane-ports 16 unit half '("CEA")))))
           :in-theory (union-theories '(s260-kv-half-row s260-common-enable s260-observed-lane
                                        (:e equal) (:e consp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-all-local-write-strobes-are-in-the-checked-write-port-inventory
  (subsetp-equal (s03-local-bank-write-enable-paths *s14-model-banks*) *s03-direct-fetch-write-paths*)
  :hints (("Goal"
           :in-theory (union-theories '((:e s03-local-bank-write-enable-paths) (:e subsetp-equal))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-every-packed-half-has-sixteen-checked-write-enables
  (implies (and (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (let ((gates (s260-bank-plane-ports 16 unit half '("CEA"))))
      (and (consp gates) (subsetp-equal gates *s03-direct-fetch-write-paths*))))
  :hints (("Goal" :cases ((equal unit "kc_mem_bank") (equal half 0))
           :in-theory (union-theories '(member-equal (:e s260-bank-plane-ports) (:e subsetp-equal)
                                        (:e consp) (:e equal) (:e endp))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-checked-zero-write-inventory-disables-each-packed-half
  (implies (and (s03-all-observed-pins-zero-p *s03-direct-fetch-write-paths* pre)
                (member-equal unit '("kc_mem_bank" "vc_mem_bank")) (member-equal half '(0 1)))
    (equal (s260-kv-half-row bank unit half t pre post) nil))
  :hints (("Goal"
           :use (s03-every-packed-half-has-sixteen-checked-write-enables
                 (:instance s03-zero-observed-pins-hold-for-a-subset (sample pre)
                            (paths (s260-bank-plane-ports 16 unit half '("CEA")))
                            (all *s03-direct-fetch-write-paths*))
                 s03-no-cache-write-row-when-all-of-its-plane-enables-are-zero)
           :in-theory (theory 'minimal-theory)
           :do-not-induct t))))

(local (defthmd s03-appending-no-core-write-rows-preserves-the-tape-write-suffix
  (equal (append (s260-tape-row t pre post) nil) (s260-tape-row t pre post))
  :hints (("Goal"
           :in-theory (union-theories '(s260-tape-row s260-observed-lane binary-append
                                        car-cons cdr-cons (:e equal) (:e endp))
                                      (theory 'minimal-theory))))))

(defthmd s03-a-fetch-clock-with-zero-core-write-strobes-has-only-the-service-tape-write-rows
  (implies (s03-all-observed-pins-zero-p *s03-direct-fetch-write-paths* pre)
    (equal (s260-source-access-rows t pre post) (s260-tape-row t pre post)))
  :hints (("Goal"
           :use (s03-all-local-write-strobes-are-in-the-checked-write-port-inventory
                 (:instance s03-zero-observed-pins-hold-for-a-subset (sample pre)
                            (paths (s03-local-bank-write-enable-paths *s14-model-banks*))
                            (all *s03-direct-fetch-write-paths*))
                 (:instance s03-zero-write-strobes-yield-no-local-core-write-rows (banks *s14-model-banks*)))
           :in-theory (union-theories '(s260-source-access-rows s03-the-checked-zero-write-inventory-disables-each-packed-half
                                        s03-appending-no-core-write-rows-preserves-the-tape-write-suffix
                                        binary-append endp (:e binary-append) (:e member-equal) (:e equal) (:e not))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))

(defthmd s03-the-measured-age-zero-clock-has-no-core-write-rows
  (b* (((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post)))
    (implies (equal (s03-measured-paths *s03-hold-age-paths* pre) '(0))
      (equal (s260-source-access-rows t observed-pre observed-post)
             (s260-tape-row t observed-pre observed-post))))
  :hints (("Goal"
           :use (s03-the-direct-fetch-observer-has-zero-core-memory-write-enables
                 (:instance s03-a-fetch-clock-with-zero-core-write-strobes-has-only-the-service-tape-write-rows
                            (pre (mv-nth 0 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                         (mv-nth 2 (s03-work-edge env)))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair env (mv-nth 1 (s03-work-edge env))
                                                                          (mv-nth 2 (s03-work-edge env)))))))
           :in-theory (theory 'minimal-theory)
           :do-not-induct t)))
