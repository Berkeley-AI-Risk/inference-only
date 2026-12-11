(in-package "SV")
(include-book "source-sampler-cdf-pair"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)
(include-book "source-sampler-mass-run"
              :uncertified-okp nil :skip-proofs-okp nil :defaxioms-okp nil :ttags :all)

(local (include-book "arithmetic/top-with-meta" :dir :system))

(defund s03-local-cdf-pass-ready-p (masses saved)
  (let ((row (nth 1 saved)) (prefix (nth 8 saved)) (target (nth 9 saved)) (selected (nth 2 saved)))
    (and (s03-typed-sampler-registers-p saved) (equal (car saved) 8)
         (unsigned-byte-p 9 row) (<= (+ row (len masses)) 512)
         (natp prefix) (<= prefix (* row #x40000000))
         (unsigned-byte-p 40 target) (unsigned-byte-p 9 selected)
         (acl2::ts-q30-masses-p masses)
         (s03-sampler-packed-rows-fit-p (car (cddddr saved)))
         (s03-read-unprocessed-scores-p masses row (car (cddddr saved))))))

(defun s03-run-local-cdf-pass (masses saved)
  (if (endp masses) saved
    (s03-run-local-cdf-pass (cdr masses) (s03-live-sampler-two-cdf-edges saved))))

(local (defthmd s03-the-next-cdf-row-is-the-head-of-the-reference-masses
  (implies (and (consp masses) (s03-read-unprocessed-scores-p masses row packed))
    (and (equal (s03-read-physical-sampler-row row packed) (car masses))
         (s03-read-unprocessed-scores-p (cdr masses) (1+ row) packed)))
  :hints (("Goal" :expand ((s03-read-unprocessed-scores-p masses row packed))
           :in-theory (theory 'minimal-theory)))))

(defthmd s03-local-cdf-pass-crosses-a-reference-interval-and-preserves-the-rest
  (let* ((row (nth 1 saved)) (prefix (nth 8 saved)) (target (nth 9 saved)) (selected (nth 2 saved))
         (next (s03-live-sampler-two-cdf-edges saved))
         (choice (if (acl2::ts-cdf-cross-p prefix (car masses) target) row selected)))
    (implies (and (consp masses) (s03-local-cdf-pass-ready-p masses saved))
      (and (equal (nth 2 next) choice)
           (equal (nth 8 next) (+ prefix (car masses)))
           (equal (nth 9 next) target)
           (if (equal row 511)
               (and (endp (cdr masses)) (equal (car next) 0))
             (and (equal (nth 1 next) (1+ row))
                  (s03-local-cdf-pass-ready-p (cdr masses) next))))))
  :hints (("Goal"
           :use (stories260k-fit03-two-local-cdf-clocks-read-and-cross-the-physical-mass-row
                 (:instance s03-the-next-cdf-row-is-the-head-of-the-reference-masses
                            (row (nth 1 saved)) (packed (car (cddddr saved))))
                 (:instance s03-source-and-local-sampler-clock-vectors-have-the-declared-four-state-widths
                            (saved (s03-live-sampler-edge saved))
                            (rom acl2::*s03-packed-sampling-image*) (inputs '(1 0 0 0 0 0 0))))
           :in-theory (e/d (s03-local-cdf-pass-ready-p s03-live-sampler-two-cdf-edges s03-live-sampler-edge
                            acl2::ts-q30-masses-p unsigned-byte-p integer-range-p)
                           (s03-sampler-local-clock s03-typed-sampler-registers-p s03-read-physical-sampler-row
                            s03-read-unprocessed-scores-p s03-sampler-packed-rows-fit-p acl2::ts-cdf-cross-p loghead)))))

(defthm stories260k-fit03-local-cdf-clock-pairs-scan-the-physical-mass-rows
  (implies (s03-local-cdf-pass-ready-p masses saved)
    (let ((next (s03-run-local-cdf-pass masses saved))
          (row (nth 1 saved)) (prefix (nth 8 saved)) (target (nth 9 saved)) (selected (nth 2 saved)))
      (and (equal (nth 2 next) (acl2::ts-scan-cdf masses prefix target row selected))
           (equal (nth 8 next) (+ prefix (acl2::ts-total masses)))
           (equal (car next) (if (equal (+ row (len masses)) 512) 0 8)))))
  :hints (("Goal"
           :induct (s03-run-local-cdf-pass masses saved)
           :in-theory (disable s03-local-cdf-pass-ready-p s03-live-sampler-two-cdf-edges acl2::ts-cdf-cross-p))
          ("Subgoal *1/2" :use (s03-local-cdf-pass-crosses-a-reference-interval-and-preserves-the-rest)
           :in-theory (enable s03-local-cdf-pass-ready-p acl2::ts-q30-masses-p))
          ("Subgoal *1/1" :in-theory (enable s03-local-cdf-pass-ready-p unsigned-byte-p integer-range-p)))
  :rule-classes nil)

(defthm stories260k-fit03-local-cdf-pass-selects-the-first-strict-interval-of-all-512-masses
  (let ((target (nth 9 saved)))
    (implies (and (s03-local-cdf-pass-ready-p masses saved)
                  (equal (len masses) 512) (equal (nth 1 saved) 0)
                  (equal (nth 8 saved) 0) (equal (nth 2 saved) 0)
                  (< target (acl2::ts-total masses)))
      (equal (nth 2 (s03-run-local-cdf-pass masses saved)) (acl2::ts-select masses target))))
  :hints (("Goal"
           :use (stories260k-fit03-local-cdf-clock-pairs-scan-the-physical-mass-rows
                 (:instance acl2::ts-scanning-all-masses-returns-the-first-strict-crossing
                            (acl2::prefix 0) (acl2::row 0) (acl2::selected 0) (acl2::target (nth 9 saved))
                            (acl2::masses masses)))
           :in-theory (e/d (s03-local-cdf-pass-ready-p unsigned-byte-p integer-range-p)
                           (s03-run-local-cdf-pass acl2::ts-select acl2::ts-total acl2::ts-scan-cdf))))
  :rule-classes nil)
