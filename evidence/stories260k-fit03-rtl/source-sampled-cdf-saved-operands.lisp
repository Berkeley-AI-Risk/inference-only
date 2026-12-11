(in-package "SV")
(include-book "source-sampler-reference-terminal-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-effect-step"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defund s03-saved-cdf-operands-match-p (saved sampled)
  (b* ((row (acl2::tp-get :row sampled))
       (prefix (acl2::tp-get :prefix sampled))
       (mass (acl2::tp-get :row-data sampled))
       (target (acl2::tp-get :target sampled))
       (selected (acl2::tp-get :selected sampled)))
    (and (equal (car saved) 9) (equal (acl2::tp-get :phase sampled) :cross)
         (equal (nth 1 saved) row) (equal (nth 8 saved) prefix) (equal (nth 5 saved) mass)
         (equal (nth 9 saved) target) (equal (nth 2 saved) selected)
         (unsigned-byte-p 9 row) (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass)
         (unsigned-byte-p 40 target) (unsigned-byte-p 9 selected))))

(local (defthmd s03-the-cdf-saved-register-projections-are-the-exact-probe-keys
  (and (equal (nth 0 *s03-sampler-register-observation-paths*) '("sampler" . "phase"))
       (equal (nth 1 *s03-sampler-register-observation-paths*) '("sampler" . "row"))
       (equal (nth 2 *s03-sampler-register-observation-paths*) '("sampler" . "selected"))
       (equal (nth 5 *s03-sampler-register-observation-paths*) '("sampler" . "row_data"))
       (equal (nth 8 *s03-sampler-register-observation-paths*) '("sampler" . "prefix"))
       (equal (nth 9 *s03-sampler-register-observation-paths*) '("sampler" . "target_work")))
  :hints (("Goal"
           :in-theory (union-theories '((:e nth) (:e equal)) (theory 'minimal-theory))))))

(make-event
  (b* ((env '(s03-source-edge-environment prior pins common))
       (pre `(mv-nth 1 (s03-work-edge ,env)))
       (saved '(s03-service-sampler-state prior))
       (contacts '*s03-sampler-register-observation-paths*))
    `(defthmd stories260k-fit03-related-saved-cdf-registers-give-the-exact-live-observer-operands
       (implies (s03-saved-cdf-operands-match-p ,saved sampled)
         (and (equal (s260-pin '("sampler" . "phase") ,pre) 9)
              (s03-cdf-physical-fields-match-reference-p ,pre sampled)))
       :hints (("Goal"
                :use (s03-expanded-work-edge-exposes-the-exact-sampler-clock-and-both-register-vectors
                      s03-the-cdf-saved-register-projections-are-the-exact-probe-keys
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 0) (observation ,pre))
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 1) (observation ,pre))
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 2) (observation ,pre))
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 5) (observation ,pre))
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 8) (observation ,pre))
                      (:instance s03-each-measured-path-is-the-corresponding-vector-entry
                                 (paths ,contacts) (index 9) (observation ,pre)))
                :in-theory (union-theories '(s03-saved-cdf-operands-match-p s03-cdf-physical-fields-match-reference-p
                                             nth (:e nth) (:e len) (:e <) (:e natp) (:e zp) (:e equal))
                                           (theory 'minimal-theory))
                :do-not '(preprocess)
                :do-not-induct t)))))
