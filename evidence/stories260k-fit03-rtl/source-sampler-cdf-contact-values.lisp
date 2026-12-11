(in-package "SV")
(include-book "source-sampler-cdf-done"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(defthmd s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
  (let ((inputs (s03-cdf-from-observed-registers pre)))
    (and (equal (s03-cdf-live-edge-p inputs)
                (and (equal (s260-pin "rst_n" pre) 1)
                     (equal (s260-pin "clear" pre) 0)
                     (equal (s260-pin "score_write" pre) 0)
                     (equal (s260-pin '("sampler" . "phase") pre) 9)))
         (equal (svex-env-lookup (make-svar :name "prefix" :delay 1) inputs)
                (s260-pin '("sampler" . "prefix") pre))
         (equal (svex-env-lookup (make-svar :name "row_data" :delay 1) inputs)
                (s260-pin '("sampler" . "row_data") pre))
         (equal (svex-env-lookup (make-svar :name "target_work" :delay 1) inputs)
                (s260-pin '("sampler" . "target_work") pre))
         (equal (svex-env-lookup (make-svar :name "row" :delay 1) inputs)
                (s260-pin '("sampler" . "row") pre))
         (equal (svex-env-lookup (make-svar :name "selected" :delay 1) inputs)
                (s260-pin '("sampler" . "selected") pre))))
  :hints (("Goal"
           :in-theory (e/d (s03-cdf-from-observed-registers s03-cdf-live-edge-p s03-measured-paths
                            s260-pin pairlis$ svex-env-lookup-of-cons-split)
                           (svex-env-lookup))
           :do-not-induct t)))

(local (defthmd s03-cdf-post-vector-contains-the-actual-prefix-and-selected-contacts
  (equal (s03-measured-paths *s03-cross-post-paths* post)
         (list (s260-pin '("sampler" . "prefix") post)
               (s260-pin '("sampler" . "selected") post)
               (s260-pin '("sampler" . "row") post)
               (s260-pin '("sampler" . "phase") post)))
  :hints (("Goal"
           :in-theory (e/d (s03-measured-paths s260-pin) (svex-env-lookup))))))

(defthmd s03-the-live-cdf-clock-updates-the-actual-prefix-and-selected-contacts
  (b* (((mv & pre post) (s03-work-edge env))
       (prefix (s260-pin '("sampler" . "prefix") pre))
       (mass (s260-pin '("sampler" . "row_data") pre))
       (target (s260-pin '("sampler" . "target_work") pre))
       (row (s260-pin '("sampler" . "row") pre))
       (selected (s260-pin '("sampler" . "selected") pre)))
    (implies (and (equal (s260-pin "rst_n" pre) 1) (equal (s260-pin "clear" pre) 0)
                  (equal (s260-pin "score_write" pre) 0)
                  (equal (s260-pin '("sampler" . "phase") pre) 9)
                  (unsigned-byte-p 39 prefix) (unsigned-byte-p 31 mass) (unsigned-byte-p 40 target)
                  (unsigned-byte-p 9 row) (unsigned-byte-p 9 selected))
      (and (equal (s260-pin '("sampler" . "prefix") post) (+ prefix mass))
           (equal (s260-pin '("sampler" . "selected") post)
                  (if (acl2::ts-cdf-cross-p prefix mass target) row selected)))))
  :hints (("Goal"
           :use (stories260k-fit03-physical-sampler-crossing-updates-the-cdf-and-exposes-the-winner
                 (:instance s03-cdf-evaluation-inputs-are-the-actual-control-and-sampler-contacts
                            (pre (mv-nth 1 (s03-source-edge env))))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-cross-pre-paths*))
                 (:instance stories260k-fit03-work-observer-preserves-measured-contacts-on-both-clock-phases
                            (paths *s03-cross-post-paths*)))
           :in-theory (union-theories '(s03-cdf-post-vector-contains-the-actual-prefix-and-selected-contacts
                                        (:e s03-known-measured-paths-p) s03-measured-paths s260-pin
                                        binary-append cons-equal car-cons cdr-cons (:e svar) (:e endp) (:e equal))
                                      (theory 'minimal-theory))
           :do-not '(preprocess)
           :do-not-induct t)))
