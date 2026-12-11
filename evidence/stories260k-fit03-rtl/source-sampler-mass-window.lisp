(in-package "SV")
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-live-history"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (defthmd s03-a-source-edge-supplies-one-sampler-control-record
  (equal (len (s03-sampler-contact-history pins prior common)) (len pins))
  :hints (("Goal" :induct (s03-sampler-contact-history pins prior common)
           :in-theory (union-theories '(s03-sampler-contact-history len endp atom
                                       car-cons cdr-cons (:e consp))
                                      (theory 'minimal-theory))))))

(local (defthmd s03-the-fourth-isolated-sampler-record-is-the-four-clock-state
  (implies (equal (len inputs) 4)
    (equal (nth 3 (s03-isolated-sampler-history inputs saved)) (s03-live-sampler-four-mass-edges saved)))
  :hints (("Goal"
           :expand ((len inputs) (len (cdr inputs)) (len (cddr inputs)) (len (cdddr inputs)))
           :cases ((and (consp inputs) (consp (cdr inputs)) (consp (cddr inputs)) (consp (cdddr inputs))))
           :in-theory (union-theories '(s03-isolated-sampler-history s03-live-sampler-four-mass-edges s03-live-sampler-edge
                                       nth endp atom len (:e zp) (:e binary-+) car-cons cdr-cons)
                                      (theory 'minimal-theory))))))

(defthmd s03-four-physical-source-clocks-follow-four-isolated-sampler-clocks
  (let ((controls (s03-sampler-contact-history pins prior common))
        (saved (s03-service-sampler-state prior)))
    (implies (and (equal (len pins) 4) (s03-active-isolated-sampler-input-history-p controls saved))
      (equal (nth 3 (s03-sampler-saved-state-history pins prior common))
             (s03-live-sampler-four-mass-edges saved))))
  :hints (("Goal"
           :use (stories260k-fit03-configured-active-sampler-follows-its-isolated-clock-with-writes-inactive
                 s03-a-source-edge-supplies-one-sampler-control-record
                 (:instance s03-the-fourth-isolated-sampler-record-is-the-four-clock-state
                            (inputs (s03-sampler-contact-history pins prior common))
                            (saved (s03-service-sampler-state prior))))
           :in-theory (theory 'minimal-theory))))

(defthm stories260k-fit03-four-configured-live-source-clocks-compute-and-store-one-reference-mass
  (let* ((controls (s03-sampler-contact-history pins prior common))
         (saved (s03-service-sampler-state prior))
         (after (nth 3 (s03-sampler-saved-state-history pins prior common)))
         (row (nth 1 saved)) (maximum (nth 3 saved)) (packed (car (cddddr saved)))
         (word (s03-read-physical-sampler-row row packed))
         (mass (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*)))
    (implies (and (equal (len pins) 4) (s03-active-isolated-sampler-input-history-p controls saved)
                  (equal (car saved) 1) (unsigned-byte-p 9 row) (s03-sampler-packed-rows-fit-p packed)
                  (unsigned-byte-p 40 maximum) (unsigned-byte-p 40 word)
                  (<= (logext 40 word) (logext 40 maximum)) (unsigned-byte-p 39 (nth 7 saved)))
      (and (equal (car after) (if (equal row 511) 5 1))
           (equal (nth 1 after) (loghead 9 (1+ row)))
           (equal (nth 3 after) maximum)
           (equal (car (cddddr after)) (s03-physical-mass-store row mass packed))
           (equal (nth 7 after) (+ (nth 7 saved) mass))
           (equal (nth 10 after) mass)
           (equal (nth 13 after) (nth 13 saved))
           (equal (nth 14 after) (nth 14 saved)))))
  :hints (("Goal"
           :use (s03-four-physical-source-clocks-follow-four-isolated-sampler-clocks
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths (env prior))
                 (:instance stories260k-fit03-four-local-source-clocks-store-one-reference-mass
                            (saved (s03-service-sampler-state prior))))
           :in-theory (theory 'minimal-theory)))
  :rule-classes nil)
