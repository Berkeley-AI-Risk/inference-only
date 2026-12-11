(in-package "SV")
(include-book "source-sampled-cdf-saved-operands"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampled-live-sampler-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-cdf-local-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-sampler-transport"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(local (defthmd s03-a-reference-cdf-update-selects-only-the-overwritten-field
  (equal (acl2::tp-get field (acl2::tp-set key value state))
         (if (equal field key) value (acl2::tp-get field state)))
  :hints (("Goal" :induct (put-assoc-equal key value state)
           :in-theory (enable acl2::tp-get acl2::tp-set put-assoc-equal)))))

(local (defthmd s03-a-nonterminal-local-reference-cdf-cycle-selects-and-adds-the-current-row
  (b* ((row (acl2::tp-get :row sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (saved (acl2::tp-get :selected sampled))
       (next (mv-nth 0 (acl2::ts-sample-clock rom sampled))))
    (implies (and (equal (acl2::tp-get :phase sampled) :cross) (unsigned-byte-p 9 row) (< row 511)
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
                  (unsigned-byte-p 40 target) (unsigned-byte-p 9 saved))
      (and (equal (acl2::tp-get :phase next) :read-mass)
           (equal (acl2::tp-get :selected next)
                  (if (acl2::ts-cdf-cross-p prefix mass target) row saved))
           (equal (acl2::tp-get :prefix next) (+ prefix mass)))))
  :hints (("Goal"
           :use ((:instance acl2::s03-reference-cdf-clock-before-the-last-row-emits-only-the-crossing
                            (acl2::sampled sampled) (acl2::rom rom)))
           :in-theory (union-theories '(acl2::ts-update s03-a-reference-cdf-update-selects-only-the-overwritten-field
                                        unsigned-byte-p integer-range-p natp mv-nth
                                        car-cons cdr-cons (:e expt) (:e equal) (:e zp) (:e binary-+) (:e endp))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t))))

(defthmd stories260k-fit03-a-related-nonterminal-cdf-pin-saves-the-reference-crossing-choice-and-prefix-sum
  (b* ((env (s03-source-edge-environment prior pins common))
       ((mv next pre &) (s03-work-edge env))
       (saved (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (reference (mv-nth 0 (acl2::ts-cycle pins edge rom sampled))))
    (implies (and (equal (car pins) 1) (not (acl2::tp-get :tx sampled)) (not (acl2::tp-get :plan sampled))
                  (not (acl2::s03-sampled-reference-receives-clear-p sampled))
                  (s03-sampled-numeric-timing-cut-ready-p saved)
                  (s03-source-isolated-sampler-controls-p (s03-measured-paths *s03-sampler-service-paths* pre))
                  (s03-saved-cdf-operands-match-p saved sampled)
                  (< (acl2::tp-get :row sampled) 511))
      (and (equal (car after) 8)
           (equal (acl2::tp-get :phase reference) :read-mass)
           (equal (nth 2 after) (acl2::tp-get :selected reference))
           (equal (nth 8 after) (acl2::tp-get :prefix reference)))))
  :hints (("Goal"
           :use (stories260k-fit03-an-active-physical-sampler-clock-with-inactive-writes-is-the-local-data-step
                 s03-a-nonterminal-local-reference-cdf-cycle-selects-and-adds-the-current-row
                 (:instance stories260k-fit03-local-cdf-clock-updates-the-saved-prefix-interval-and-selection
                            (saved (s03-service-sampler-state prior))
                            (seed 0) (index 0) (score 0) (rom acl2::*s03-packed-sampling-image*))
                 (:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :phase))
                 (:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :selected))
                 (:instance acl2::s03-the-released-reference-pin-sampler-data-is-the-actual-local-sampler-result
                            (acl2::pins pins) (acl2::edge edge) (acl2::rom rom) (acl2::s sampled) (acl2::field :prefix)))
           :in-theory (union-theories '(s03-saved-cdf-operands-match-p s03-sampled-numeric-timing-cut-ready-p
                                        s03-typed-sampler-registers-p s03-live-sampler-edge
                                        cons-equal car-cons cdr-cons (:e member-equal) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
