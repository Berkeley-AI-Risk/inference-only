(in-package "SV")
(include-book "source-sampled-pre-head-cache-half-fetch"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-direct-fetch-rom-tape-roles"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-direct-fetch-role-table"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "std/alists/strip-cars" :dir :system))
(local (include-book "std/lists/append" :dir :system))

(local (defthmd s03-the-two-selected-cache-halves-report-one-name-if-and-only-if-active
  (let ((half (acl2::logbit 14 address)) (row (list bank key word)))
    (equal (strip-cars (append (if (and active (equal 0 half)) (list row) nil)
                               (if (and active (equal 1 half)) (list row) nil)))
           (if active (list bank) nil)))
  :hints (("Goal"
           :cases (active)
           :in-theory (e/d (acl2::logbit bitp strip-cars binary-append)
                           (logtail loghead))
           :do-not-induct t))))

(local (defthmd s03-the-age-zero-observation-reports-each-requested-cache-bank-once
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (unit (if (eq bank :kc) "kc_mem_bank" "vc_mem_bank"))
       (active (equal pc (if (eq bank :kc) 43 51))))
    (implies (and (member-equal bank '(:kc :vc)) (natp pc) (< pc 98)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (equal (strip-cars (append (s260-kv-half-row bank unit 0 nil observed-pre observed-post)
                                 (s260-kv-half-row bank unit 1 nil observed-pre observed-post)))
             (if active (list bank) nil))))
  :hints (("Goal"
           :use ((:instance s03-a-released-cache-fetch-half-reports-only-its-selected-sampled-reference-read (half 0))
                 (:instance s03-a-released-cache-fetch-half-reports-only-its-selected-sampled-reference-read (half 1))
                 (:instance s03-the-two-selected-cache-halves-report-one-name-if-and-only-if-active
                            (active (equal pc (if (eq bank :kc) 43 51)))
                            (address (s14-flat-address (list bank ell j (+ (* 8 (logtail 1 i)) k))))
                            (key (list bank ell j (+ (* 8 (logtail 1 i)) k)))
                            (word (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                 (acl2::tp-get :ram sampled) nil nil))))
           :in-theory (union-theories '(acl2::strip-cars-of-append strip-cars car-cons cdr-cons
                                        (:e bitp) (:e equal) (:e endp) (:e binary-append))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(local (defthmd s03-the-physical-fetch-bank-names-append-the-local-and-nonlocal-group-names
  (equal (strip-cars (s260-source-access-rows nil pre post))
         (append (strip-cars (s260-local-bank-rows *s14-model-banks* nil pre post))
                 (strip-cars (append (s260-kv-half-row :kc "kc_mem_bank" 0 nil pre post)
                                     (s260-kv-half-row :kc "kc_mem_bank" 1 nil pre post)))
                 (strip-cars (append (s260-kv-half-row :vc "vc_mem_bank" 0 nil pre post)
                                     (s260-kv-half-row :vc "vc_mem_bank" 1 nil pre post)))
                 (strip-cars (append (s260-tape-row nil pre post) (s260-rom-rows pre post)))))
  :hints (("Goal"
           :in-theory (union-theories '(s260-source-access-rows acl2::strip-cars-of-append acl2::associativity-of-append
                                        (:e not) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-an-age-zero-observation-lists-exactly-the-distinct-required-direct-fetch-banks
  (b* ((env (s03-source-edge-environment prior pin (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       ((mv observed-pre observed-post) (s03-core-effect-probe-pair env pre post))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (names (strip-cars (s260-source-access-rows nil observed-pre observed-post))))
    (implies (and (natp pc) (< pc 98) (s14-progress-domain cursor)
                  (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled)) (equal (car pin) 1)
                  (equal (s03-head-contact "cancel" pre) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (equal names (s03-direct-fetch-bank-inventory pc))))
  :hints (("Goal"
           :use (s03-the-actual-local-fetch-observer-reports-only-the-required-distinct-bank-roles
                 (:instance s03-the-age-zero-observation-reports-each-requested-cache-bank-once (bank :kc))
                 (:instance s03-the-age-zero-observation-reports-each-requested-cache-bank-once (bank :vc))
                 s03-an-age-zero-observation-reports-only-the-requested-rom-or-tape-roles
                 (:instance s03-the-physical-fetch-bank-names-append-the-local-and-nonlocal-group-names
                            (pre (mv-nth 0 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))
                            (post (mv-nth 1 (s03-core-effect-probe-pair
                                    (s03-source-edge-environment prior pin (s260-source-configuration))
                                    (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration))))
                                    (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pin (s260-source-configuration)))))))))
           :in-theory (union-theories '(s03-direct-fetch-bank-inventory s03-direct-fetch-nonlocal-roles
                                        acl2::associativity-of-append (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
