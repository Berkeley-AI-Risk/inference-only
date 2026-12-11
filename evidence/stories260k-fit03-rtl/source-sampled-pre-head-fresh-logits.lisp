(in-package "SV")
(include-book "source-sampled-pre-head-logit-clear-entry"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "reference-sampled-logit-fresh-vector"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags nil)

(local (defthmd s03-the-binary-working-cursor-bounds-the-token-position
  (implies (s14-progress-domain (list 1 0 98 0 0 0 0 0 pos pos))
    (and (natp pos) (< pos 128)))
  :hints (("Goal"
           :in-theory (union-theories '(s14-progress-domain unsigned-byte-p integer-range-p
                                        car-cons cdr-cons natp (:e expt) (:e equal))
                                      (theory 'minimal-theory))
           :do-not-induct t))))

(make-event
  (let* ((rom '(acl2::stories260k-fixed-rom))
         (tape '(acl2::tp-get :tape sampled))
         (ram '(acl2::tp-get :ram sampled))
         (scores `(acl2::s03-reference-final-head-score-vector ,rom pos ,ram ,tape))
         (base `((equal (s03-pre-head-saved-cursor prior) (list 1 0 98 0 0 0 0 0 pos pos))
                 (s03-sampled-pre-head-memory-matches-p prior ,rom sampled greedy tail shadow dirty marks)
                 (equal (len tail) 2) (true-listp (acl2::tp-get :plan sampled))
                 (not (acl2::tp-get :tx sampled))
                 (subsetp-equal dirty acl2::*m5d-head-writes*)
                 (acl2::s03-marked-normalization-lanes-are-clean-p marks dirty))))
    `(defthmd stories260k-fit03-the-physical-pc98-handoff-has-the-normalized-inputs-and-the-fresh-seeded-score-result
       (implies (and ,@base)
         (and (s03-physical-normalization-matches-reference-p prior ,ram ,tape)
              (acl2::s03-reference-logit-clear-pin-state-p ,rom pos sampled)
              (equal (acl2::tp-get :index sampled) 0)
              (equal (acl2::tp-get :age sampled) 0)
              (equal (acl2::ts-sample ,scores (car (car (acl2::tp-get :exp ,rom))) rng)
                     (acl2::ts-fresh-sample ,rom ,tape rng))))
       :hints (("Goal"
                :use (s03-the-binary-working-cursor-bounds-the-token-position
                      stories260k-fit03-the-related-pre-head-memory-at-pc98-selects-the-actual-reference-logit-clear-clock
                      stories260k-fit03-the-reached-pc98-physical-normalization-bank-matches-every-lane-of-the-actual-reference-ram
                      (:instance acl2::stories260k-fit03-the-cached-head-scores-select-the-same-token-and-rng-state-as-fresh-seeded-inference
                                 (acl2::rom ,rom) (acl2::sampled sampled) (acl2::greedy greedy)
                                 (acl2::tail tail) (acl2::shadow shadow) (acl2::dirty dirty)
                                 (acl2::marks marks) (acl2::pos pos) (acl2::rng rng)))
                :in-theory (union-theories '(s03-sampled-pre-head-memory-matches-p s03-sampled-source-cursor-aligned-p
                                             acl2::s03-reference-logit-clear-pin-state-p acl2::s03-scratch-state-ready-p
                                             nth car-cons cdr-cons (:e nfix) (:e zp) (:e equal) (:e binary-+))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
