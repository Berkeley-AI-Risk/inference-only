(in-package "SV")
(include-book "source-sampler-mass-clock"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defun s03-read-unprocessed-scores-p (scores row packed)
  (if (endp scores) t
    (and (equal (s03-read-physical-sampler-row row packed) (car scores))
         (s03-read-unprocessed-scores-p (cdr scores) (1+ row) packed))))

(defun s03-run-local-mass-pass (scores saved)
  (if (endp scores) saved
    (s03-run-local-mass-pass (cdr scores) (s03-live-sampler-four-mass-edges saved))))

(defund s03-local-mass-pass-ready-p (scores saved)
  (let ((row (nth 1 saved)) (maximum (nth 3 saved)) (total (nth 7 saved)))
    (and (s03-typed-sampler-registers-p saved) (equal (car saved) 1)
         (unsigned-byte-p 9 row) (unsigned-byte-p 40 maximum)
         (natp total) (<= total (* row #x40000000)) (<= (+ row (len scores)) 512)
         (s03-bounded-score-words-p scores maximum)
         (s03-read-unprocessed-scores-p scores row (car (cddddr saved))))))

(local (defthmd s03-declared-packed-sampler-memory-fits-both-four-state-words
  (implies (s03-typed-sampler-registers-p saved)
    (s03-sampler-packed-rows-fit-p (car (cddddr saved))))
  :hints (("Goal"
           :in-theory (e/d (s03-typed-sampler-registers-p s03-four-state-words-fit-the-declared-widths-p
                            s03-sampler-packed-rows-fit-p)
                           (unsigned-byte-p integer-range-p 4vec->upper 4vec->lower 4vec-p))))))

(local (defthmd s03-mass-pass-row-keeps-later-scores
  (implies (and (natp first) (unsigned-byte-p 9 writing)
                (< writing first) (<= (+ first (len scores)) 512)
                (unsigned-byte-p 31 mass) (s03-sampler-packed-rows-fit-p packed)
                (s03-read-unprocessed-scores-p scores first packed))
    (s03-read-unprocessed-scores-p scores first (s03-physical-mass-store writing mass packed)))
  :hints (("Goal" :induct (s03-read-unprocessed-scores-p scores first packed)
           :in-theory (e/d (unsigned-byte-p integer-range-p)
                           (s03-read-physical-sampler-row s03-physical-mass-store)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
                            (index writing) (probe first)))))))

(local (defthmd s03-reference-mass-is-a-bounded-natural
  (let ((mass (acl2::ts-mass maximum score acl2::*s03-source-sampling-image*)))
    (and (natp mass) (<= mass #x40000000)))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (list score)) (acl2::best maximum)
                            (acl2::table acl2::*s03-source-sampling-image*)))
           :in-theory (disable acl2::ts-mass)))))

(defund s03-reference-mass-for-word (word maximum)
  (acl2::ts-mass (logext 40 maximum) (logext 40 word) acl2::*s03-source-sampling-image*))

(local (defthmd s03-local-mass-pass-steps-its-remaining-scores-and-total
  (implies (and (consp scores) (s03-local-mass-pass-ready-p scores saved))
    (let* ((after (s03-live-sampler-four-mass-edges saved))
           (row (nth 1 saved)) (maximum (nth 3 saved))
           (mass (s03-reference-mass-for-word (car scores) maximum)))
      (and (equal (nth 7 after) (+ (nth 7 saved) mass))
           (equal (nth 3 after) maximum)
           (equal (car (cddddr after)) (s03-physical-mass-store row mass (car (cddddr saved))))
           (equal (nth 13 after) (nth 13 saved)) (equal (nth 14 after) (nth 14 saved))
           (if (equal row 511)
               (and (endp (cdr scores)) (equal (car after) 5) (equal (nth 1 after) 0))
             (and (equal (nth 1 after) (1+ row))
                  (s03-local-mass-pass-ready-p (cdr scores) after))))))
  :hints (("Goal"
           :use (s03-declared-packed-sampler-memory-fits-both-four-state-words
                 stories260k-fit03-four-local-source-clocks-store-one-reference-mass
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge (s03-live-sampler-edge (s03-live-sampler-edge saved))))
                            (inputs '(1 0 0 0 0 0 0)) (rom acl2::*s03-packed-sampling-image*))
                 (:instance s03-reference-mass-is-a-bounded-natural
                            (maximum (logext 40 (nth 3 saved))) (score (logext 40 (car scores))))
                 (:instance s03-mass-pass-row-keeps-later-scores
                            (scores (cdr scores)) (first (1+ (nth 1 saved))) (writing (nth 1 saved))
                            (mass (s03-reference-mass-for-word (car scores) (nth 3 saved)))
                            (packed (car (cddddr saved)))))
           :in-theory (e/d (s03-local-mass-pass-ready-p s03-reference-mass-for-word
                            s03-bounded-score-words-p s03-live-sampler-four-mass-edges s03-live-sampler-edge
                            unsigned-byte-p integer-range-p)
                           (s03-sampler-local-clock s03-typed-sampler-registers-p s03-read-physical-sampler-row
                            s03-physical-mass-store acl2::ts-mass logext loghead))))))

(defthm stories260k-fit03-local-mass-pass-sums-the-reference-masses
  (implies (s03-local-mass-pass-ready-p scores saved)
    (let* ((after (s03-run-local-mass-pass scores saved))
           (maximum (nth 3 saved))
           (masses (acl2::ts-masses (s03-signed-score-words scores) (logext 40 maximum)
                                    acl2::*s03-source-sampling-image*))
           (end (+ (nth 1 saved) (len scores))))
      (and (equal (nth 7 after) (+ (nth 7 saved) (acl2::ts-total masses)))
           (equal (nth 3 after) maximum)
           (equal (nth 13 after) (nth 13 saved)) (equal (nth 14 after) (nth 14 saved))
           (equal (nth 1 after) (loghead 9 end))
           (equal (car after) (if (equal end 512) 5 1)))))
  :hints (("Goal"
           :induct (s03-run-local-mass-pass scores saved)
           :in-theory (e/d (s03-reference-mass-for-word s03-signed-score-words)
                           (s03-local-mass-pass-ready-p s03-live-sampler-four-mass-edges
                            s03-read-physical-sampler-row s03-physical-mass-store acl2::ts-mass logext loghead)))
          ("Subgoal *1/2" :use (s03-local-mass-pass-steps-its-remaining-scores-and-total))
          ("Subgoal *1/1" :in-theory (enable s03-local-mass-pass-ready-p unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defun s03-install-reference-mass-rows (masses row packed)
  (if (endp masses) packed
    (s03-install-reference-mass-rows
     (cdr masses) (1+ row) (s03-physical-mass-store row (car masses) packed))))

(defthm stories260k-fit03-local-mass-pass-installs-the-reference-mass-rows
  (implies (s03-local-mass-pass-ready-p scores saved)
    (let* ((after (s03-run-local-mass-pass scores saved))
           (maximum (nth 3 saved))
           (masses (acl2::ts-masses (s03-signed-score-words scores) (logext 40 maximum)
                                    acl2::*s03-source-sampling-image*)))
      (equal (car (cddddr after))
             (s03-install-reference-mass-rows masses (nth 1 saved) (car (cddddr saved))))))
  :hints (("Goal"
           :induct (s03-run-local-mass-pass scores saved)
           :in-theory (e/d (s03-reference-mass-for-word s03-signed-score-words s03-install-reference-mass-rows)
                           (s03-local-mass-pass-ready-p s03-live-sampler-four-mass-edges
                            s03-read-physical-sampler-row s03-physical-mass-store acl2::ts-mass logext loghead)))
          ("Subgoal *1/2" :use (s03-local-mass-pass-steps-its-remaining-scores-and-total)))
  :rule-classes nil)

(local (defthmd s03-installing-reference-masses-has-the-addressed-row-values
  (implies (and (natp row) (unsigned-byte-p 9 probe)
                (<= (+ row (len masses)) 512) (acl2::ts-q30-masses-p masses))
    (equal (s03-read-physical-sampler-row probe (s03-install-reference-mass-rows masses row packed))
           (if (and (<= row probe) (< probe (+ row (len masses))))
               (nth (- probe row) masses)
             (s03-read-physical-sampler-row probe packed))))
  :hints (("Goal"
           :induct (s03-install-reference-mass-rows masses row packed)
           :in-theory (e/d (unsigned-byte-p integer-range-p acl2::ts-q30-masses-p)
                           (s03-read-physical-sampler-row s03-physical-mass-store)))
          ("Subgoal *1/2"
           :use ((:instance stories260k-fit03-source-mass-store-replaces-the-score-and-holds-all-other-rows
                            (index row) (mass (car masses))))))))

(local (defthm s03-reference-masses-retain-score-list-length
  (equal (len (acl2::ts-masses (s03-signed-score-words scores) best table)) (len scores))
  :hints (("Goal" :induct (s03-signed-score-words scores)
           :in-theory (e/d (s03-signed-score-words acl2::ts-masses) (acl2::ts-mass logext))))))

(local (defthmd s03-mass-pass-ready-exact-row-bound
  (implies (s03-local-mass-pass-ready-p scores saved)
    (and (natp (nth 1 saved)) (<= (+ (nth 1 saved) (len scores)) 512)))
  :hints (("Goal" :in-theory (e/d (s03-local-mass-pass-ready-p unsigned-byte-p integer-range-p)
                                  (s03-bounded-score-words-p s03-typed-sampler-registers-p))))))

(defthm stories260k-fit03-each-addressed-physical-mass-after-the-pass-is-the-reference-mass
  (let* ((after (s03-run-local-mass-pass scores saved))
         (row (nth 1 saved)) (maximum (nth 3 saved))
         (masses (acl2::ts-masses (s03-signed-score-words scores) (logext 40 maximum)
                                  acl2::*s03-source-sampling-image*)))
    (implies (and (s03-local-mass-pass-ready-p scores saved) (unsigned-byte-p 9 probe))
      (equal (s03-read-physical-sampler-row probe (car (cddddr after)))
             (if (and (<= row probe) (< probe (+ row (len scores))))
                 (nth (- probe row) masses)
               (s03-read-physical-sampler-row probe (car (cddddr saved)))))))
  :hints (("Goal"
           :use (s03-sampling-image-is-q30 s03-mass-pass-ready-exact-row-bound
                 stories260k-fit03-local-mass-pass-installs-the-reference-mass-rows
                 (:instance acl2::ts-mass-table-produces-q30-masses
                            (acl2::scores (s03-signed-score-words scores)) (acl2::best (logext 40 (nth 3 saved)))
                            (acl2::table acl2::*s03-source-sampling-image*))
                 (:instance s03-installing-reference-masses-has-the-addressed-row-values
                            (row (nth 1 saved)) (packed (car (cddddr saved)))
                            (masses (acl2::ts-masses (s03-signed-score-words scores) (logext 40 (nth 3 saved))
                                                    acl2::*s03-source-sampling-image*))))
           :in-theory (union-theories '(s03-reference-masses-retain-score-list-length)
                                      (theory 'minimal-theory))))
  :rule-classes nil)
