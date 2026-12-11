(in-package "SV")
(include-book "source-sampler-cdf-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-draw-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-product-loop"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-live-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-run-uninterrupted-sampler (count saved)
  (if (zp count) saved
    (s03-run-uninterrupted-sampler (1- count) (s03-live-sampler-edge saved))))

(defthmd s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks
  (implies (and (natp first) (natp second))
    (equal (s03-run-uninterrupted-sampler (+ first second) saved)
           (s03-run-uninterrupted-sampler second (s03-run-uninterrupted-sampler first saved))))
  :hints (("Goal" :induct (s03-run-uninterrupted-sampler first saved)
           :in-theory (disable s03-live-sampler-edge))))

(local (defthmd s03-uninterrupted-four-and-two-sampler-clock-groups
  (and (equal (s03-run-uninterrupted-sampler 4 saved) (s03-live-sampler-four-mass-edges saved))
       (equal (s03-run-uninterrupted-sampler 2 saved) (s03-live-sampler-two-draw-edges saved))
       (equal (s03-run-uninterrupted-sampler 2 saved) (s03-live-sampler-two-cdf-edges saved)))
  :hints (("Goal" :in-theory (union-theories '(s03-run-uninterrupted-sampler s03-live-sampler-four-mass-edges
                                              s03-live-sampler-two-draw-edges s03-live-sampler-two-cdf-edges
                                              (:e zp) (:e binary-+))
                                             (theory 'minimal-theory))
           :expand ((:free (s) (s03-run-uninterrupted-sampler 4 s))
                    (:free (s) (s03-run-uninterrupted-sampler 3 s))
                    (:free (s) (s03-run-uninterrupted-sampler 2 s))
                    (:free (s) (s03-run-uninterrupted-sampler 1 s))
                    (:free (s) (s03-run-uninterrupted-sampler 0 s)))))))

(defthmd s03-the-ordered-mass-pass-takes-four-source-clocks-per-row
  (equal (s03-run-local-mass-pass scores saved)
         (s03-run-uninterrupted-sampler (* 4 (len scores)) saved))
  :hints (("Goal" :induct (s03-run-local-mass-pass scores saved)
           :in-theory (disable s03-live-sampler-edge s03-live-sampler-four-mass-edges
                               s03-run-uninterrupted-sampler))
          ("Subgoal *1/2"
           :use (s03-uninterrupted-four-and-two-sampler-clock-groups
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks
                            (first 4) (second (* 4 (len (cdr scores)))))))
          ("Subgoal *1/1" :expand ((s03-run-uninterrupted-sampler 0 saved)))))

(defthmd s03-the-ordered-draw-takes-two-source-clocks
  (equal (s03-live-sampler-two-draw-edges saved) (s03-run-uninterrupted-sampler 2 saved))
  :hints (("Goal" :use s03-uninterrupted-four-and-two-sampler-clock-groups
           :in-theory (theory 'minimal-theory))))

(defthmd s03-the-product-pass-runs-the-same-uninterrupted-source-clock
  (equal (s03-run-local-product-clocks count saved) (s03-run-uninterrupted-sampler count saved))
  :hints (("Goal" :induct (s03-run-local-product-clocks count saved)
           :in-theory (union-theories '(s03-run-local-product-clocks s03-run-uninterrupted-sampler
                                       s03-live-sampler-edge s03-configured-local-product-clock (:e binary-+))
                                      (theory 'minimal-theory)))))

(defthmd s03-the-ordered-cdf-pass-takes-two-source-clocks-per-row
  (equal (s03-run-local-cdf-pass masses saved)
         (s03-run-uninterrupted-sampler (* 2 (len masses)) saved))
  :hints (("Goal" :induct (s03-run-local-cdf-pass masses saved)
           :in-theory (disable s03-live-sampler-edge s03-live-sampler-two-cdf-edges
                               s03-run-uninterrupted-sampler))
          ("Subgoal *1/2"
           :use (s03-uninterrupted-four-and-two-sampler-clock-groups
                 (:instance s03-joining-two-uninterrupted-sampler-runs-adds-their-clocks
                            (first 2) (second (* 2 (len (cdr masses)))))))
          ("Subgoal *1/1" :expand ((s03-run-uninterrupted-sampler 0 saved)))))

(defthmd s03-last-item-in-the-isolated-history-is-the-uninterrupted-sampler-run
  (implies (consp edges)
    (equal (car (last (s03-isolated-sampler-history edges saved)))
           (s03-run-uninterrupted-sampler (len edges) saved)))
  :hints (("Goal" :induct (s03-isolated-sampler-history edges saved)
           :in-theory (e/d (s03-isolated-sampler-history s03-live-sampler-edge s03-run-uninterrupted-sampler last)
                           (s03-sampler-local-clock))
           :expand ((:free (s) (s03-run-uninterrupted-sampler 1 s))
                    (:free (s) (s03-run-uninterrupted-sampler 0 s))))))

(defthmd s03-sampler-contact-history-has-one-row-per-pin-edge
  (equal (len (s03-sampler-contact-history pins prior common)) (len pins))
  :hints (("Goal" :induct (s03-sampler-contact-history pins prior common)
           :in-theory (union-theories '(s03-sampler-contact-history len endp atom car-cons cdr-cons)
                                      (theory 'minimal-theory)))))

(local (defthmd s03-a-nonempty-physical-history-has-positive-length
  (implies (consp pins) (< 0 (len pins)))
  :hints (("Goal" :expand ((len pins))))))

(defthm stories260k-fit03-uncancelled-active-source-sampler-can-be-read-back-as-an-uninterrupted-clock-run
  (let ((controls (s03-sampler-contact-history pins prior common))
        (saved (s03-service-sampler-state prior)))
    (implies (and (consp pins) (s03-active-isolated-sampler-input-history-p controls saved))
      (equal (car (last (s03-sampler-saved-state-history pins prior common)))
             (s03-run-uninterrupted-sampler (len pins) saved))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-active-sampler-follows-its-isolated-clock-with-writes-inactive
                 s03-sampler-contact-history-has-one-row-per-pin-edge
                 s03-a-nonempty-physical-history-has-positive-length
                 (:instance s03-last-item-in-the-isolated-history-is-the-uninterrupted-sampler-run
                            (edges (s03-sampler-contact-history pins prior common))
                            (saved (s03-service-sampler-state prior))))
           :in-theory (union-theories '((:t len) acl2::len-when-atom)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
