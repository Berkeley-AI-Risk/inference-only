(in-package "SV")
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-gap-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-reconstruct"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampler-mass-value"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "sampled-reference/sampled/service"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (include-book "centaur/bitops/ihsext-basics" :dir :system))

(local (defthmd s03-cropping-and-sign-extending-a-known-sampler-field-recovers-its-value
  (implies (and (posp width) (if signedp (signed-byte-p width value) (unsigned-byte-p width value)))
    (equal (s260-pin-word (loghead width value) width signedp) value))
  :hints (("Goal"
           :in-theory (enable s260-pin-word 4vec-part-select 4vec-rsh 4vec-shift-core
                              4vec-zero-ext 4vec 2vec-p 2vec->val 4vec->upper 4vec->lower
                              bitops::loghead-of-loghead-2 acl2::logext-identity)))))

(local (defthmd s03-sampler-signed-gap-fits-and-is-the-difference-of-decoded-operands
  (implies (and (signed-byte-p 40 maximum) (signed-byte-p 40 score) (<= score maximum))
    (let ((gap (- maximum score)))
      (and (equal (logext 40 (loghead 40 maximum)) maximum)
           (equal (logext 40 (loghead 40 score)) score)
           (unsigned-byte-p 40 (loghead 40 maximum))
           (unsigned-byte-p 40 (loghead 40 score))
           (unsigned-byte-p 40 gap)
           (equal (loghead 40 gap) gap)
           (equal (s260-pin-word gap 40 nil) gap))))
  :hints (("Goal"
           :use ((:instance acl2::ts-signed-score-difference-fits-the-fitted-word
                            (acl2::best maximum) (acl2::score score))
                 (:instance s03-cropping-and-sign-extending-a-known-sampler-field-recovers-its-value
                            (width 40) (signedp nil) (value (- maximum score))))
           :in-theory (enable acl2::loghead-identity acl2::logext-identity)))))

(local (defthmd s03-the-seventh-sampler-register-vector-position
  (equal (nth 6 saved) (caddr (cddddr saved)))
  :hints (("Goal" :in-theory (enable nth)))))

(local (defthmd s03-the-sampler-gap-clock-updates-the-seventh-register
  (b* ((after (s03-sampler-local-clock before (list 1 0 0 seed 0 index payload) rom)))
    (implies (and (equal (len before) 18) (equal (car before) 2)
                  (unsigned-byte-p 40 (nth 3 before)) (unsigned-byte-p 40 (nth 5 before)))
      (equal (nth 6 after) (loghead 40 (- (logext 40 (nth 3 before)) (logext 40 (nth 5 before)))))))
  :hints (("Goal"
           :use ((:instance stories260k-fit03-local-sampler-clock-computes-the-signed-score-gap
                            (saved before) (score payload)))
           :in-theory (union-theories '(s03-select-sampler-field-expressions member-equal
                                        s03-the-seventh-sampler-register-vector-position
                                        car-cons cdr-cons cons-equal (:e equal) (:e zp) (:e binary-+))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-gap-observer-compares-decoded-reference-operands
  (implies (and (equal (s260-pin "rst_n" pre) 1)
                (equal (s260-pin "clear" pre) 0)
                (equal (s03-sampler-effect-word "phase" 4 nil pre) 2)
                (equal (s03-sampler-effect-word "row" 9 nil pre) row)
                (equal (s03-sampler-effect-word "maximum" 40 t pre) maximum)
                (equal (s03-sampler-effect-word "row_data" 40 t pre) score)
                (equal (s03-sampler-effect-word "difference" 40 nil post) (- maximum score)))
    (equal (s03-observed-sampler-phase-effects pre post owner)
           (list (list :gap owner row maximum score (- maximum score)))))
  :hints (("Goal" :in-theory (enable s03-observed-sampler-phase-effects)))))

(local (defthmd s03-the-gap-clock-of-the-reference-reports-its-decoded-operands
  (implies (and (equal (acl2::tp-get :phase reference) :gap)
                (unsigned-byte-p 9 (acl2::tp-get :row reference))
                (signed-byte-p 40 (acl2::tp-get :maximum reference))
                (signed-byte-p 40 (acl2::tp-get :row-data reference)))
    (equal (mv-nth 1 (acl2::ts-sample-clock rom reference))
           (list (list :gap (acl2::tp-get :owner reference) (acl2::tp-get :row reference)
                       (acl2::tp-get :maximum reference) (acl2::tp-get :row-data reference)
                       (- (acl2::tp-get :maximum reference) (acl2::tp-get :row-data reference))))))
  :hints (("Goal"
           :in-theory (enable acl2::ts-sample-clock unsigned-byte-p signed-byte-p integer-range-p nfix ifix)))))

(defthmd s03-observed-sampler-gap-matches-its-reference-record-when-the-saved-operands-agree
  (b* ((env (s03-source-edge-environment prior pins (s260-source-configuration)))
       ((mv next pre post) (s03-work-edge env))
       (before (s03-service-sampler-state prior))
       (after (s03-service-sampler-state next))
       (row (acl2::tp-get :row reference))
       (maximum (acl2::tp-get :maximum reference))
       (score (acl2::tp-get :row-data reference))
       (owner (acl2::tp-get :owner reference)))
    (implies (and (equal (acl2::tp-get :phase reference) :gap)
                  (unsigned-byte-p 9 row) (signed-byte-p 40 maximum) (signed-byte-p 40 score)
                  (<= score maximum)
                  (equal (car before) 2) (equal (nth 1 before) row)
                  (equal (nth 3 before) (loghead 40 maximum))
                  (equal (nth 5 before) (loghead 40 score))
                  (equal (s03-measured-paths *s03-sampler-service-paths* pre) (list 1 0 0 seed 0 index payload)))
      (and (equal (nth 6 after) (- maximum score))
           (equal (s03-observed-sampler-phase-effects pre post owner)
                  (mv-nth 1 (acl2::ts-sample-clock rom reference))))))
  :hints (("Goal"
           :use ((:instance s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                            (common (s260-source-configuration)))
                 (:instance s03-saved-sampler-state-is-a-complete-register-list (env prior))
                 (:instance s03-released-sampler-input-vector-gives-the-observed-control-pins
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (score payload))
                 (:instance s03-the-sampler-gap-clock-updates-the-seventh-register
                            (before (s03-service-sampler-state prior)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-sampler-signed-gap-fits-and-is-the-difference-of-decoded-operands
                            (maximum (acl2::tp-get :maximum reference)) (score (acl2::tp-get :row-data reference)))
                 (:instance s03-the-gap-clock-of-the-reference-reports-its-decoded-operands)
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "phase") (width 4) (signedp nil) (index 0))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "row") (width 9) (signedp nil) (index 1))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "maximum") (width 40) (signedp t) (index 3))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state prior)) (name "row_data") (width 40) (signedp t) (index 5))
                 (:instance s03-an-observed-sampler-word-decodes-the-corresponding-saved-word
                            (observation (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (saved (s03-service-sampler-state
                                    (mv-nth 0 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration))))))
                            (name "difference") (width 40) (signedp nil) (index 6))
                 (:instance s03-cropping-and-sign-extending-a-known-sampler-field-recovers-its-value
                            (value (acl2::tp-get :row reference)) (width 9) (signedp nil))
                 (:instance s03-cropping-and-sign-extending-a-known-sampler-field-recovers-its-value
                            (value (acl2::tp-get :maximum reference)) (width 40) (signedp t))
                 (:instance s03-cropping-and-sign-extending-a-known-sampler-field-recovers-its-value
                            (value (acl2::tp-get :row-data reference)) (width 40) (signedp t))
                 (:instance s03-gap-observer-compares-decoded-reference-operands
                            (pre (mv-nth 1 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (post (mv-nth 2 (s03-work-edge (s03-source-edge-environment prior pins (s260-source-configuration)))))
                            (row (acl2::tp-get :row reference))
                            (maximum (acl2::tp-get :maximum reference))
                            (score (acl2::tp-get :row-data reference))
                            (owner (acl2::tp-get :owner reference))))
           :in-theory (union-theories '(acl2::loghead-identity
                                        (:e s260-pin-word) (:e posp) (:e len) (:e nth) (:e cons) (:e equal)
                                        nth (:e zp) (:e binary-+) (:e <) (:e natp))
                                      (theory 'minimal-theory))
           :do-not-induct t)))
