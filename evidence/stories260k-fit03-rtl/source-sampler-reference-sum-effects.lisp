(in-package "SV")
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reference-sum-state"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))
(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-an-unsigned-known-sampler-sum-word-decodes-to-its-raw-value
  (implies (and (posp width) (unsigned-byte-p width word))
    (equal (s260-pin-word word width nil) word))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                              acl2::loghead-identity)))))

(local (defthmd s03-all-sum-ports-fit-their-observed-widths
  (implies (and (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total))
    (and (natp row)
         (unsigned-byte-p 40 mass)
         (unsigned-byte-p 40 total)
         (unsigned-byte-p 40 (+ total mass))))
  :hints (("Goal" :in-theory (enable unsigned-byte-p integer-range-p)))))

(local (defthmd s03-observed-sum-clock-records-the-held-inputs-and-actual-store
  (implies (and (equal (s260-pin "rst_n" pre) 1)
                (equal (s260-pin "clear" pre) 0)
                (equal (s260-pin "score_write" pre) 0)
                (equal (s03-sampler-effect-word "phase" 4 nil pre) 4)
                (equal (s03-sampler-effect-word "row" 9 nil pre) row)
                (equal (s03-sampler-effect-word "total" 40 nil pre) total)
                (equal (s03-sampler-effect-word "mass" 31 nil pre) mass)
                (equal (s03-sampler-effect-word "total" 40 nil post) (+ total mass))
                (natp row) (unsigned-byte-p 40 mass)
                (equal (s03-read-physical-sampler-row row (s260-pin '("sampler" . "rows") post)) mass))
    (equal (s03-observed-sampler-phase-effects pre post owner)
           (list (list :mass-store owner row mass) (list :mass-add owner total mass (+ total mass)))))
  :hints (("Goal"
           :use ((:instance s03-an-unsigned-known-sampler-sum-word-decodes-to-its-raw-value
                            (width 40) (word mass)))
           :in-theory (union-theories '(s03-observed-sampler-phase-effects binary-append
                                        car-cons cdr-cons (:e posp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(defthmd s03-observed-sampler-mass-store-and-add-match-the-reference-clock-in-order
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre post) (s03-work-edge env))
       (before (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (row (acl2::tp-get :row sampled))
       (mass (acl2::tp-get :mass sampled))
       (total (acl2::tp-get :total sampled)))
    (implies (and (equal (acl2::tp-get :phase sampled) :sum)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 31 mass) (unsigned-byte-p 39 total)
                  (equal (car before) 4) (equal (nth 1 before) row)
                  (equal (nth 10 before) mass) (equal (nth 7 before) total)
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre)
                         (list 1 0 0 seed 0 index payload)))
      (and (equal (nth 4 after) (s03-physical-mass-store row mass (nth 4 before)))
           (equal (nth 7 after) (+ total mass))
           (equal (s03-observed-sampler-phase-effects pre post (acl2::tp-get :owner sampled))
                  (mv-nth 1 (acl2::ts-sample-clock rom sampled))))))
  :hints (("Goal"
           :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                 (:instance s03-saved-sampler-state-is-a-complete-register-list (env prior))
                 (:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (score payload))
                 (:instance s03-sampler-mass-and-total-advance-together-on-the-local-sum-clock
                            (saved (s03-service-sampler-state prior)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-all-sum-ports-fit-their-observed-widths
                            (row (acl2::tp-get :row sampled)) (mass (acl2::tp-get :mass sampled))
                            (total (acl2::tp-get :total sampled)))
                 s03-reference-sum-clock-stores-the-addressed-mass-and-adds-it-to-the-total
                 (:instance stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
                            (index (acl2::tp-get :row sampled)) (probe (acl2::tp-get :row sampled))
                            (mass (acl2::tp-get :mass sampled)) (packed (nth 4 (s03-service-sampler-state prior))))
                 (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                            (paths *s03-sampler-register-observation-paths*) (index 4)
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (name "phase") (width 4) (signedp nil) (index 0))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (name "row") (width 9) (signedp nil) (index 1))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (name "mass") (width 31) (signedp nil) (index 10))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state prior)) (name "total") (width 40) (signedp nil) (index 7))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins common)))))
                            (name "total") (width 40) (signedp nil) (index 7))
                 (:instance s03-observed-sum-clock-records-the-held-inputs-and-actual-store
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins common))))
                            (row (acl2::tp-get :row sampled)) (mass (acl2::tp-get :mass sampled))
                            (total (acl2::tp-get :total sampled)) (owner (acl2::tp-get :owner sampled))))
           :in-theory (union-theories '(s03-an-unsigned-known-sampler-sum-word-decodes-to-its-raw-value
                                        nth (:e len) (:e posp) (:e nth) (:e cons) (:e equal) (:e natp)
                                        (:e zp) (:e binary-+) (:e <) (:e s260-pin-word))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
