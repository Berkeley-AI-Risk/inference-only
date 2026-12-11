(in-package "SV")
(include-book "source-sampler-effect-registers"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-phase-effects"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-row-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-work-contact-projection"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-saved-environment"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-unsigned-sampler-row-is-unchanged-by-natural-fix
  (implies (unsigned-byte-p 9 row)
    (equal (nfix row) row))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p nfix)))))

(local (defthmd s03-saved-sampler-registers-are-independent-of-the-configuration-and-pins
  (equal (s03-service-sampler-state (s03-source-edge-environment prior pins common))
         (s03-service-sampler-state prior))
  :hints (("Goal"
           :use ((:instance s03-projecting-only-saved-delays-is-independent-of-the-service-pins-and-model
                            (xs *s03-source-sampler-state-expressions*)))
           :in-theory (union-theories '(s03-service-sampler-state (:e svexlist-vars) (:e subsetp-equal)
                                        (:e intersectp-equal) (:e svarlist-fix) (:e svex-alist-keys) (:e cons))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-decoding-the-cropped-sampler-word-recovers-a-reference-value-in-range
  (implies (and (posp width)
                (if signedp (signed-byte-p width value) (unsigned-byte-p width value)))
    (equal (s260-pin-word (loghead width value) width signedp) value))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                              bitops::loghead-of-loghead-2 acl2::logext-identity)))))

(local (defthmd s03-the-observed-sampler-read-fields-are-positions-in-the-register-vector
  (implies (equal (s03-measured-paths *s03-sampler-register-observation-paths* obs) saved)
    (and (equal (s260-pin '("sampler" . "phase") obs) (car saved))
         (equal (s260-pin '("sampler" . "row") obs) (nth 1 saved))
         (equal (s260-pin '("sampler" . "row_data") obs) (nth 5 saved))))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin nth)
                           (svex-env-lookup))
           :do-not-induct t))))

(local (defthmd s03-the-released-read-input-vector-exposes-binary-reset-and-clear
  (implies (equal (s03-measured-paths *s03-sampler-service-paths* pre) (list 1 0 0 seed 0 index score))
    (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin cons-equal)
                           (svex-env-lookup))))))

(local (defthmd s03-a-sampler-read-effect-reports-the-decoded-data-of-its-post-edge-register
  (b* ((signedp (equal phase 1)))
    (implies (and (member-equal phase '(1 8)) (unsigned-byte-p 9 row)
                  (if signedp (signed-byte-p 40 value) (unsigned-byte-p 40 value))
                  (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) phase)
                  (equal (s260-pin '("sampler" . "row") pre) row)
                  (equal (s260-pin '("sampler" . "row_data") post) (loghead 40 value)))
      (equal (s03-observed-sampler-phase-effects pre post owner)
             (list (list (if signedp :read-score :read-mass) owner row value)))))
  :hints (("Goal"
           :cases ((equal phase 1))
           :use ((:instance s03-decoding-the-cropped-sampler-word-recovers-a-reference-value-in-range
                            (width 40) (signedp (equal phase 1)))
                 (:instance s03-decoding-the-cropped-sampler-word-recovers-a-reference-value-in-range
                            (width 9) (signedp nil) (value row)))
           :in-theory (union-theories '(s03-observed-sampler-phase-effects s03-sampler-effect-word
                                        acl2::loghead-identity (:e s260-pin-word) (:e equal)
                                        (:e unsigned-byte-p) (:e posp) (:e member-equal) member-equal)
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthm stories260k-fit03-the-released-physical-sampler-read-effect-is-the-reference-read-at-the-same-row
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv & pre post) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (phase (car saved))
       (row (nth 1 saved))
       (word (acl2::ts-row row reference))
       (owner (acl2::tp-get :owner reference)))
    (implies (and (member-equal phase '(1 8)) (unsigned-byte-p 9 row)
                  (equal (acl2::tp-get :phase reference) (if (equal phase 1) :read-score :read-mass))
                  (equal (acl2::tp-get :row reference) row)
                  (if (equal phase 1) (signed-byte-p 40 word) (unsigned-byte-p 40 word))
                  (equal (s03-read-physical-sampler-row row (car (cddddr saved))) (loghead 40 word))
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre) (list 1 0 0 seed 0 index score)))
      (equal (s03-observed-sampler-phase-effects pre post owner)
             (mv-nth 1 (acl2::ts-sample-clock rom reference)))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-the-sampler-effect-observer-reads-the-exact-saved-registers-before-and-after-the-edge
                            (common (s260-source-configuration)))
                 (:instance s03-saved-sampler-registers-are-independent-of-the-configuration-and-pins
                            (common (s260-source-configuration)))
                 (:instance stories260k-fit03-configured-source-clock-reads-the-selected-physical-sampler-row
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-sampler-service-paths*)
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-work-projection-preserves-the-source-state
                            (env (s03-source-edge-environment prior pins (s260-source-configuration))))
                 (:instance s03-the-observed-sampler-read-fields-are-positions-in-the-register-vector
                            (obs (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-the-observed-sampler-read-fields-are-positions-in-the-register-vector
                            (obs (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))))
                 (:instance s03-the-released-read-input-vector-exposes-binary-reset-and-clear
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                 (:instance s03-a-sampler-read-effect-reports-the-decoded-data-of-its-post-edge-register
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (phase (car (s03-service-sampler-state prior))) (row (nth 1 (s03-service-sampler-state prior)))
                            (value (acl2::ts-row (nth 1 (s03-service-sampler-state prior)) reference))
                            (owner (acl2::tp-get :owner reference))))
           :cases ((equal (car (s03-service-sampler-state prior)) 1))
           :in-theory (union-theories '(acl2::ts-sample-clock s03-unsigned-sampler-row-is-unchanged-by-natural-fix
                                        cons-equal car-cons cdr-cons nth member-equal
                                        (:e zp) (:e equal) (:e mv-nth) (:e binary-+)
                                        (:e s03-known-measured-paths-p))
                                      (theory 'minimal-theory))
           :do-not-induct t))
  :rule-classes nil)
