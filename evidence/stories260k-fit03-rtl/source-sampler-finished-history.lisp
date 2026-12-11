(in-package "SV")
(include-book "source-sampler-duration"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-numerical-execution"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthm s03-signed-score-projection-keeps-the-list-length
  (equal (len (s03-signed-score-words scores)) (len scores))
  :hints (("Goal" :induct (s03-signed-score-words scores)
           :in-theory (disable logext)))))

(local (defthmd s03-reference-mass-loop-count-is-score-list-length
  (equal (len (s03-reference-sampling-masses scores)) (len scores))
  :hints (("Goal"
           :use ((:instance acl2::ts-mass-count-is-score-count
                           (acl2::scores (s03-signed-score-words scores))
                           (acl2::best (acl2::ts-maximum (s03-signed-score-words scores)))
                           (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (union-theories '(s03-reference-sampling-masses s03-signed-score-projection-keeps-the-list-length)
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-full-local-sampling-sequence-takes-3138-source-clocks
  (implies (equal (len scores) 512)
    (equal (s03-local-sampling-finish scores saved) (s03-run-uninterrupted-sampler 3138 saved)))
  :hints (("Goal"
           :use (s03-reference-mass-loop-count-is-score-list-length
                 s03-the-ordered-mass-pass-takes-four-source-clocks-per-row
                 (:instance s03-the-ordered-draw-takes-two-source-clocks
                            (saved (s03-local-sampling-after-masses scores saved)))
                 (:instance s03-the-product-pass-runs-the-same-uninterrupted-source-clock
                            (count 64) (saved (s03-local-sampling-after-draw scores saved)))
                 (:instance s03-the-ordered-cdf-pass-takes-two-source-clocks-per-row
                            (masses (s03-reference-sampling-masses scores))
                            (saved (s03-local-sampling-after-product scores saved)))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2048) (second 2))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2050) (second 64))
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks (first 2114) (second 1024)))
           :in-theory (union-theories '(s03-local-sampling-finish s03-local-sampling-after-masses
                                       s03-local-sampling-after-draw s03-local-sampling-after-product
                                       (:e natp) (:e binary-+) (:e binary-*))
                                      (theory 'minimal-theory))))))

(defthm stories260k-fit03-3138-released-active-source-edges-give-the-reference-token-from-a-prepared-score-bank
  (let* ((controls (s03-sampler-contact-history pins prior common))
         (saved (s03-service-sampler-state prior))
         (after (car (last (s03-sampler-saved-state-history pins prior common)))))
    (implies (and (s03-local-sampling-entry-p scores saved) (equal (len pins) 3138)
                  (s03-active-isolated-sampler-input-history-p controls saved))
      (equal (nth 2 after)
             (car (acl2::ts-sample (s03-signed-score-words scores) acl2::*s03-source-sampling-image*
                                 (list (nth 13 saved) (nth 14 saved)))))))
  :hints (("Goal"
           :use (stories260k-fit03-uncancelled-active-source-sampler-can-be-read-back-as-an-uninterrupted-clock-run
                 (:instance stories260k-fit03-ordered-local-sampler-clocks-return-the-reference-sampled-token
                            (saved (s03-service-sampler-state prior)))
                 (:instance s03-the-full-local-sampling-sequence-takes-3138-source-clocks
                            (saved (s03-service-sampler-state prior))))
           :in-theory (union-theories '(s03-local-sampling-entry-p (:t len) acl2::len-when-atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
