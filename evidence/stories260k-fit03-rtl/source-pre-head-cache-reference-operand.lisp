(in-package "SV")
(include-book "source-pre-head-cache-fetch-wait"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-word-agreement"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-pre-head-cache-invariant-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-a-cropped-cache-reference-word-fits-sixteen-bits
  (unsigned-byte-p 16 (loghead 16 value))
  :hints (("Goal" :in-theory (enable bitops::unsigned-byte-p-of-loghead)))))

(defund s03-cache-issue-word (bank prior fetch-pin wait-pin issue-pin)
  (b* ((common (s260-source-configuration))
       ((mv fetched & &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv waited & &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment waited issue-pin common))))
    (car (s03-measured-paths (list (s03-cache-read-data-path bank)) pre))))

(local (defthmd s03-each-bit-in-a-cache-word-is-unaffected-by-cropping-the-reference-integer
  (implies (unsigned-byte-p 4 bit)
    (equal (4vec-part-select bit 1 (loghead 16 value)) (4vec-part-select bit 1 (ifix value))))
  :hints (("Goal"
           :in-theory (e/d (4vec-part-select 4vec-rsh 4vec-shift-core 4vec-zero-ext
                            4vec 2vec-p 2vec->val 4vec->upper 4vec->lower 4vec-p-when-integerp
                            unsigned-byte-p integer-range-p)
                           (loghead logtail))))))

(local (defthmd s03-the-binary-issue-selector-makes-the-observed-cache-word-sixteen-bits-wide
  (b* ((common (s260-source-configuration))
       ((mv & pre &) (s03-work-edge (s03-source-edge-environment saved pin common)))
       (word (car (s03-measured-paths (list (s03-cache-read-data-path bank)) pre))))
    (implies (and (member-equal bank '(:kc :vc)) (bitp (s03-cache-selector-saved bank saved)))
      (and (4vec-p word) (unsigned-byte-p 16 (4vec->upper word)) (unsigned-byte-p 16 (4vec->lower word)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-cache-read-word-observes-only-the-selected-saved-bank-registers
                            (prior saved) (pins pin) (common (s260-source-configuration)))
                 (:instance s03-the-packed-saved-cache-word-has-two-sixteen-bit-components
                            (half (s03-cache-selector-saved bank saved))))
           :in-theory (union-theories '(car-cons) (theory 'minimal-theory))
           :do-not-induct t))))

(local (defthmd s03-the-fetch-and-wait-return-the-matching-sampled-cache-bit-at-issue
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (key (list bank ell j (+ (* 8 (logtail 1 i)) k)))
       (ram (acl2::tp-get :ram sampled))
       (word (loghead 16 (acl2::tp-read key ram nil nil))))
    (implies (and (member-equal bank '(:kc :vc)) (unsigned-byte-p 4 bit)
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior ram))
      (equal (4vec-part-select bit 1 (s03-cache-issue-word bank prior fetch-pin wait-pin issue-pin))
             (4vec-part-select bit 1 word))))
  :hints (("Goal"
           :use (stories260k-fit03-the-released-cache-fetch-and-wait-deliver-the-old-data-bit-to-the-issue-contact
                 (:instance s03-an-active-sampled-cache-read-selects-one-initialized-reference-key
                            (age 0) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-initialized-cache-matches-reference-p-necc
                            (key (list bank ell j (+ (* 8 (logtail 1 i)) k)))
                            (cursor (list 1 0 (if (eq bank :kc) 43 51) 0 i j k ell pos limit))
                            (saved prior) (ram (acl2::tp-get :ram sampled)))
                 (:instance s03-each-bit-in-a-cache-word-is-unaffected-by-cropping-the-reference-integer
                            (value (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k)) (acl2::tp-get :ram sampled) nil nil))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-issue-word s03-cache-bit-matches-reference-ram-p
                                        s03-pre-head-cache-reference-address member-equal car-cons ifix
                                        (:type-prescription acl2::tp-read) (:e <) (:e consp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-cache-issue-port-receives-the-encoded-word-of-the-active-sampled-reference-read
  (b* ((common (s260-source-configuration))
       ((mv fetched fetch &) (s03-work-edge (s03-source-edge-environment prior fetch-pin common)))
       ((mv & wait &) (s03-work-edge (s03-source-edge-environment fetched wait-pin common)))
       (pc (if (eq bank :kc) 43 51))
       (cursor (list 1 0 pc 0 i j k ell pos limit))
       (decoded (acl2::s03-sampled-decoded-instruction sampled))
       (keys (s03-ordinary-reference-read-keys bank (cddar decoded) (cadr decoded)))
       (ref (acl2::tp-read (car keys) (acl2::tp-get :ram sampled) nil nil)))
    (implies (and (member-equal bank '(:kc :vc))
                  (s14-progress-domain cursor) (equal (s03-pre-head-saved-cursor prior) cursor)
                  (s03-sampled-source-cursor-aligned-p prior rom sampled greedy tail shadow dirty)
                  (consp (acl2::tp-get :plan sampled))
                  (equal (car fetch-pin) 1) (equal (s03-head-contact "cancel" fetch) 0)
                  (equal (car wait-pin) 1) (equal (s03-head-contact "cancel" wait) 0)
                  (s03-initialized-cache-matches-reference-p cursor prior (acl2::tp-get :ram sampled)))
      (equal (s03-cache-issue-word bank prior fetch-pin wait-pin issue-pin) (loghead 16 ref))))
  :hints (("Goal"
           :use ((:instance s03-an-active-sampled-cache-read-selects-one-initialized-reference-key
                            (age 0) (pc (if (eq bank :kc) 43 51)))
                 (:instance s03-the-fetch-and-wait-return-the-matching-sampled-cache-bit-at-issue
                            (bit (s03-cache-word-bits-match-reference-p-witness
                                  (s03-cache-issue-word bank prior fetch-pin wait-pin issue-pin)
                                  (loghead 16 (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                              (acl2::tp-get :ram sampled) nil nil)))))
                 (:instance stories260k-fit03-the-released-cache-fetch-and-wait-deliver-the-old-data-bit-to-the-issue-contact
                            (bit 0))
                 (:instance s03-the-binary-issue-selector-makes-the-observed-cache-word-sixteen-bits-wide
                            (saved (mv-nth 0 (s03-work-edge
                                      (s03-source-edge-environment
                                       (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior fetch-pin (s260-source-configuration))))
                                       wait-pin (s260-source-configuration)))))
                            (pin issue-pin))
                 (:instance s03-a-sixteen-bit-cache-word-with-matching-bits-is-the-encoded-reference
                            (word (s03-cache-issue-word bank prior fetch-pin wait-pin issue-pin))
                            (reference (loghead 16 (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                                  (acl2::tp-get :ram sampled) nil nil))))
                 (:instance s03-a-cropped-cache-reference-word-fits-sixteen-bits
                            (value (acl2::tp-read (list bank ell j (+ (* 8 (logtail 1 i)) k))
                                                  (acl2::tp-get :ram sampled) nil nil))))
           :cases ((eq bank :kc))
           :in-theory (union-theories '(s03-cache-issue-word s03-cache-word-bits-match-reference-p
                                        member-equal car-cons (:e <) (:e equal) (:e unsigned-byte-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
